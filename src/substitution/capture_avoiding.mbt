// Bounded-stack substitution (issue #13).
//
// `Substitution::apply` and `GenericSubstitution::apply_once` are one
// algorithm, specified by structural recursion over the binding view:
//
//   s(opaque)          = opaque
//   s(x)               = σ(x) if x ∈ dom σ, else x
//   s(h a1 ... an)     = s(h) s(a1) ... s(an)
//   s(bind y. b)       = bind y. σ∖y (b)                    if no capture
//                      = bind y'. (σ∖y)∖y' (b[y := y'])     otherwise
//
// where the binder captures when some `x ∈ dom(σ∖y)` occurs free in `b` and
// `y` occurs free in `σ(x)`, and `y'` is fresh for `σ∖y`, `b` and `y`.
//
// It runs as one loop over a heap array of pending work (the scheme of
// `@syntax`'s `rebuild`): `Visit` nodes in pre-order, head first, and
// assemble them in post-order from a heap array of results. The host stack
// depth is constant in the nesting depth of both the term and the
// replacements.
//
// Bound occurrences are renamed as we visit them. We never traverse an
// inserted replacement or rebuild the body separately for each freshening.

///|
/// A body mentions the union of its free variables and its binder names.
/// Keeping them separate lets us apply outer renamings to free names only.
priv struct BodyNames {
  free : @hashset.HashSet[@core.Name]
  binders : @hashset.HashSet[@core.Name]
}

///|
priv enum NameTask[N] {
  Collect(N)
  LeaveBinder(@core.Name, BodyNames)
}

///|
/// Visit siblings right to left, recording binder bodies on exit. Popping
/// the summaries then gives exactly the binder order of the substitution
/// (pre-order, left to right), even for shared subtrees. Application nodes
/// need no frame because their children's names are simply unioned.
fn[N : @syntax.BindingSyntax] collect_body_names(
  body : N,
  nested : Array[BodyNames],
) -> BodyNames {
  let tasks : Array[NameTask[N]] = [Collect(body)]
  let mut free = @hashset.HashSet::empty()
  let mut binders = @hashset.HashSet::empty()
  while tasks.pop() is Some(task) {
    match task {
      Collect(node) =>
        match @syntax.BindingSyntax::project(node) {
          Opaque => ()
          Variable(name) => free = free.insert(name)
          Apply(head, arguments) => {
            tasks.push(Collect(head))
            for argument in arguments {
              tasks.push(Collect(argument))
            }
          }
          Bind(name, inner) => {
            tasks.push(LeaveBinder(name, { free, binders, }))
            tasks.push(Collect(inner))
            free = @hashset.HashSet::empty()
            binders = @hashset.HashSet::empty()
          }
        }
      LeaveBinder(name, outer) => {
        nested.push({ free, binders, })
        free = outer.free.union(free.remove(name))
        binders = outer.binders.union(binders.insert(name))
      }
    }
  }
  { free, binders, }
}

///|
/// Outer renamings act simultaneously on the free names of this body.
/// An old name can still occur as a binder inside it.
fn BodyNames::after_renaming(
  self : BodyNames,
  renamed : @hashmap.HashMap[@core.Name, @core.Name],
) -> @hashset.HashSet[@core.Name] {
  let mut free = self.free
  let mut bound = self.binders
  for from, to_ in renamed {
    if self.free.contains(from) {
      free = free.remove(from)
      bound = bound.insert(to_)
    }
  }
  free.union(bound)
}

///|
/// Index replacement free variables by the binder that could capture them.
/// Constructed only on reaching a binder with an active substitution.
fn[N : @syntax.BindingSyntax] capture_sources(
  entries : Array[(@core.Name, N)],
) -> Map[@core.Name, Array[@core.Name]] {
  let sources : Map[@core.Name, Array[@core.Name]] = Map([])
  for (source, replacement) in entries {
    for name in @syntax.generic_free_variables(replacement) {
      match sources.get(name) {
        Some(names) => names.push(source)
        None => sources.set(name, [source])
      }
    }
  }
  sources
}

///|
/// Local to one call of apply or then. The reverse index covers all entries, while
/// the active map and its cached support follow the current lexical scope.
priv struct Scope[N] {
  entries : Array[(@core.Name, N)]
  // A singleton (the beta rule) needs neither a lookup table nor a reverse
  // index. Its only entry is either visible or hidden by a binder.
  active : Map[@core.Name, N]?
  mut single : N?
  mut single_free : @hashset.HashSet[@core.Name]?
  mut renamed : @hashmap.HashMap[@core.Name, @core.Name]
  nested : Array[BodyNames]
  mut sources : Map[@core.Name, Array[@core.Name]]?
  mut support : @hashset.HashSet[@core.Name]?
}

///|
fn[N : @syntax.BindingSyntax] Scope::active_names(
  self : Scope[N],
) -> @hashset.HashSet[@core.Name] {
  if self.support is Some(names) {
    return names
  }
  let mut used = @hashset.HashSet::empty()
  if self.active is Some(active) {
    for source, replacement in active {
      used = used.insert(source).union(@syntax.generic_all_names(replacement))
    }
  } else {
    let (source, replacement) = self.entries[0]
    used = @syntax.generic_all_names(replacement).insert(source)
  }
  self.support = Some(used)
  used
}

///|
/// The new binder already shadows both a substitution and an outer
/// renaming of the same name. Consume one summary per binder, even when
/// the binder cannot capture anything.
fn[N : @syntax.BindingSyntax] Scope::binder_name(
  self : Scope[N],
  name : @core.Name,
  body : N,
) -> @core.Name {
  let cached = self.nested.pop()
  let candidates = match self.active {
    None => {
      guard self.single is Some(replacement) else { return name }
      let free = match self.single_free {
        Some(free) => free
        None => {
          let free = @syntax.generic_free_variables(replacement)
          self.single_free = Some(free)
          free
        }
      }
      if !free.contains(name) {
        return name
      }
      [self.entries[0].0]
    }
    Some(active) => {
      if active.is_empty() {
        return name
      }
      let sources = match self.sources {
        Some(index) => index
        None => {
          let index = capture_sources(self.entries)
          self.sources = Some(index)
          index
        }
      }
      guard sources.get(name) is Some(candidates) else { return name }
      candidates
    }
  }
  let names = match cached {
    Some(names) => names
    None => collect_body_names(body, self.nested)
  }
  // Fresh outer names cannot be active substitution sources, so the
  // original free set suffices for the capture test. Freshening itself
  // needs the names after applying outer renamings.
  for source in candidates {
    if self.active is Some(active) && !active.contains(source) {
      continue
    }
    if names.free.contains(source) {
      let used = self.active_names().union(names.after_renaming(self.renamed))
      return @core.fresh_name(name, used)
    }
  }
  name
}

///|
priv enum SubstituteTask[N] {
  Visit(N)
  BuildApply(Int32)
  // Restore the shadowed substitution and the outer bound renaming on exit.
  BuildBind(
    @core.Name,
    @core.Name,
    N?,
    @hashmap.HashMap[@core.Name, @core.Name],
  )
}

///|
/// Simultaneous capture-avoiding substitution. The entries have distinct
/// source names. A replacement is shared and never substituted into.
fn[N : @syntax.BindingSyntax] substitute(
  entries : Array[(@core.Name, N)],
  root : N,
) -> N {
  if entries.is_empty() {
    return root
  }
  // In particular, beta reduction of the identity shares its argument
  // without inspecting it, however large it may be.
  match @syntax.BindingSyntax::project(root) {
    Opaque => return root
    Variable(name) => {
      for (source, replacement) in entries {
        if name == source {
          return replacement
        }
      }
      return root
    }
    _ => ()
  }
  Scope::new(entries).apply(root)
}

///|
/// Prepare a nonempty substitution once for all the terms in a composition.
fn[N] Scope::new(entries : Array[(@core.Name, N)]) -> Scope[N] {
  let single = entries.length() == 1
  {
    entries,
    active: if single {
      None
    } else {
      Some(Map(entries[:]))
    },
    single: if single {
      Some(entries[0].1)
    } else {
      None
    },
    single_free: None,
    renamed: @hashmap.HashMap::empty(),
    nested: [],
    sources: None,
    support: None,
  }
}

///|
/// Each BuildBind restores the outer scope. At the end of a traversal
/// all entries are active again and no renamings or summaries remain.
fn[N : @syntax.BindingSyntax] Scope::apply(scope : Scope[N], root : N) -> N {
  let entries = scope.entries
  let tasks : Array[SubstituteTask[N]] = [Visit(root)]
  let results : Array[N] = []
  while tasks.pop() is Some(task) {
    match task {
      Visit(node) =>
        match @syntax.BindingSyntax::project(node) {
          Opaque => results.push(node)
          Variable(name) =>
            match scope.renamed.get(name) {
              Some(fresh) =>
                results.push(@syntax.BindingSyntax::variable(fresh))
              None =>
                if scope.active is Some(active) {
                  results.push(active.get_or_default(name, node))
                } else if name == entries[0].0 && scope.single is Some(value) {
                  results.push(value)
                } else {
                  results.push(node)
                }
            }
          Apply(head, arguments) => {
            tasks.push(BuildApply(arguments.length()))
            for i = arguments.length() - 1; i >= 0; i = i - 1 {
              tasks.push(Visit(arguments[i]))
            }
            tasks.push(Visit(head))
          }
          Bind(name, body) => {
            let outer = scope.renamed
            let shadowed = if scope.active is Some(active) {
              active.remove_and_get(name)
            } else if entries[0].0 == name {
              if outer.is_empty() && scope.nested.is_empty() {
                // The only source is hidden, with no pending renamings.
                results.push(node)
                continue
              }
              let prev = scope.single
              scope.single = None
              prev
            } else {
              None
            }
            if shadowed is Some(_) {
              scope.support = None
            }
            scope.renamed = outer.remove(name)
            let binder = scope.binder_name(name, body)
            if binder != name {
              scope.renamed = scope.renamed.insert(name, binder)
            }
            tasks.push(BuildBind(name, binder, shadowed, outer))
            tasks.push(Visit(body))
          }
        }
      BuildApply(arity) => {
        let base = results.length() - arity
        let arguments = Array::makei(arity, fn(i) { results[base + i] })
        let head = results[base - 1]
        results.truncate(base - 1)
        results.push(@syntax.BindingSyntax::apply(head, arguments))
      }
      BuildBind(name, binder, shadowed, outer) => {
        if shadowed is Some(replacement) {
          if scope.active is Some(active) {
            active.set(name, replacement)
          } else {
            scope.single = Some(replacement)
          }
          scope.support = None
        }
        scope.renamed = outer
        let last = results.length() - 1
        results[last] = @syntax.BindingSyntax::bind(binder, results[last])
      }
    }
  }
  results[0]
}
