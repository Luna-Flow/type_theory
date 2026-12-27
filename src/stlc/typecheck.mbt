///|
/// An application contributes a batch of arguments in its original lexical
/// context. Batches are pushed outermost first, so a redex body can prepend
/// its own arguments without copying or scanning the outstanding suffix.
priv struct Arguments {
  ctx : TypeContext
  terms : Array[Term]
  mut next : Int32
}

///|
/// The spine is nonempty and each batch has at least one unconsumed term.
/// Only the current typing continuation owns the cursor. The source arrays
/// and contexts remain immutable.
fn next_argument(spine : Array[Arguments]) -> (TypeContext, Term) {
  let batch = spine[spine.length() - 1]
  let term = batch.terms[batch.next]
  batch.next += 1
  if batch.next == batch.terms.length() {
    ignore(spine.pop())
  }
  (batch.ctx, term)
}

///|
/// Public typing is a view of the single typed-plan elaborator. The private
/// machine lives in `typed_plan.mbt`. These wrappers only need the type.
pub fn infer(
  sig : Signature,
  ctx : TypeContext,
  term : Term,
) -> Result[Ty, TypeError] {
  match build_typed_plan(sig, TermPlan(ctx, term, None), record=false) {
    Ok((ty, _)) => Ok(ty)
    Err(error) => Err(error)
  }
}

///|
pub fn check(
  sig : Signature,
  ctx : TypeContext,
  term : Term,
  expected : Ty,
) -> Result[Unit, TypeError] {
  match
    build_typed_plan(sig, TermPlan(ctx, term, Some(expected)), record=false) {
    Ok(_) => Ok(())
    Err(error) => Err(error)
  }
}
