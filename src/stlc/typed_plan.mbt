///|
/// The evaluator's environment mirrors the typing context. Variables store
/// their level. Each operand records the context length at its source so
/// that bindings introduced by intermediate redexes cannot capture it.
priv enum TypedPlan {
  PlanValue(Atom)
  PlanVariable(Int32)
  PlanBind(TypedPlan)
  PlanApply(TypedPlan, Ty, Int32, TypedPlan)
  PlanLet(Int32, TypedPlan, TypedPlan)
}

///|
priv enum PlanControl {
  // None requests inference, Some(expected) requests checking.
  TermPlan(TypeContext, Term, Ty?)
  SpinePlan(TypeContext, Term, Array[Arguments], Ty?)
  ArgumentsPlan(Array[Arguments], Ty, TypedPlan?)
  ReturnPlan(Ty, TypedPlan?)
}

///|
priv enum PlanFrame {
  PlanHead(Array[Arguments])
  PlanArgument(Array[Arguments], Int32, TypedPlan?, Ty, Ty)
  PlanCompare(Ty)
  PlanRedexFirst(TypeContext, @core.Name, Term, Array[Arguments], Ty?, Int32)
  PlanRedexRest(Int32, TypedPlan)
  PlanBindBody(Ty)
}

///|
/// Single source of typing rules for infer, check and normalization.
/// Infer the first redex argument before inspecting the body, then resume
/// the remaining spine in its original mode. Only the body sees the new
/// binding. Trailing arguments retain their original contexts (issue #1).
/// When only the type is requested, no execution nodes are built. The
/// optional plan never participates in a typing decision.
fn build_typed_plan(
  sig : Signature,
  start : PlanControl,
  record~ : Bool,
) -> Result[(Ty, TypedPlan?), TypeError] {
  let frames : Array[PlanFrame] = []
  for control = start {
    match control {
      TermPlan(ctx, term, mode) => {
        // Leaves have the same synthesized type in either mode. Check it
        // directly, avoiding a comparison frame for every atomic argument.
        let mut plan : TypedPlan? = None
        let ty = match term {
          @syntax.Value(atom) => {
            if record {
              plan = Some(PlanValue(atom))
            }
            match atom {
              Atom::UnitLit => Ty::Unit
              Atom::Const(name) =>
                match sig.lookup(name) {
                  Some(ty) => ty
                  None => return Err(TypeError::UnknownConstant(name))
                }
            }
          }
          @syntax.Variable(name) => {
            guard ctx.level(name) is Some(level) else {
              return Err(TypeError::UnboundVariable(name))
            }
            if record {
              plan = Some(PlanVariable(level))
            }
            ctx.entries[level].1
          }
          @syntax.Apply(_, _) => continue SpinePlan(ctx, term, [], mode)
          @syntax.Bind(name, body) => {
            guard mode is Some(Ty::Arrow(domain, codomain) as arrow) else {
              return Err(TypeError::CannotInferLambda)
            }
            frames.push(PlanBindBody(arrow))
            continue TermPlan(
                ctx.extend_with(name, domain),
                body,
                Some(codomain),
              )
          }
        }
        if mode is Some(expected) && ty != expected {
          break Err(TypeError::TypeMismatch(expected~, actual=ty))
        }
        continue ReturnPlan(ty, plan)
      }
      SpinePlan(ctx, term, spine, mode) => {
        // Flatten the entire head before typing it. In particular an empty
        // application nested in the head is still the first error (issue #2).
        let mut head = term
        while head is @syntax.Apply(inner, terms) {
          if terms.is_empty() {
            return Err(TypeError::EmptyApplication)
          }
          spine.push({ ctx, terms, next: 0, })
          head = inner
        }
        if spine.is_empty() {
          continue TermPlan(ctx, head, mode)
        }
        match head {
          @syntax.Bind(parameter, body) => {
            let (argument_ctx, argument) = next_argument(spine)
            frames.push(
              PlanRedexFirst(
                ctx,
                parameter,
                body,
                spine,
                mode,
                argument_ctx.length,
              ),
            )
            continue TermPlan(argument_ctx, argument, None)
          }
          _ => {
            match mode {
              Some(expected) => frames.push(PlanCompare(expected))
              None => ()
            }
            frames.push(PlanHead(spine))
            continue TermPlan(ctx, head, None)
          }
        }
      }
      ArgumentsPlan(spine, ty, function) => {
        if spine.is_empty() {
          continue ReturnPlan(ty, function)
        }
        match ty {
          Ty::Arrow(domain, codomain) => {
            let (ctx, argument) = next_argument(spine)
            frames.push(
              PlanArgument(spine, ctx.length, function, domain, codomain),
            )
            continue TermPlan(ctx, argument, Some(domain))
          }
          actual => break Err(TypeError::ExpectedFunction(actual))
        }
      }
      ReturnPlan(ty, plan) =>
        match frames.pop() {
          None => break Ok((ty, plan))
          Some(PlanHead(spine)) => continue ArgumentsPlan(spine, ty, plan)
          Some(PlanArgument(spine, depth, function, domain, codomain)) => {
            let applied = match (function, plan) {
              (Some(f), Some(arg)) => Some(PlanApply(f, domain, depth, arg))
              _ => None
            }
            continue ArgumentsPlan(spine, codomain, applied)
          }
          Some(PlanCompare(expected)) => {
            if ty != expected {
              break Err(TypeError::TypeMismatch(expected~, actual=ty))
            }
            continue control
          }
          Some(PlanBindBody(arrow)) =>
            continue ReturnPlan(arrow, plan.map(fn(body) { PlanBind(body) }))
          Some(PlanRedexFirst(ctx, parameter, body, spine, mode, depth)) => {
            if plan is Some(argument) {
              frames.push(PlanRedexRest(depth, argument))
            }
            continue SpinePlan(
                ctx.extend_with(parameter, ty),
                body,
                spine,
                mode,
              )
          }
          Some(PlanRedexRest(depth, argument)) =>
            continue ReturnPlan(
                ty,
                plan.map(fn(rest) { PlanLet(depth, argument, rest) }),
              )
        }
    }
  }
}
