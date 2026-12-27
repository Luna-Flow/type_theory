///|
test "substitution accepts generic values and avoids capture" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let term : @syntax.Term[Int32] = Bind(
    y,
    Apply(Variable(x), [Value(1), Variable(y)]),
  )
  let result = @substitution.Substitution::singleton(x, Variable(y)).apply(term)
  let expected : @syntax.Term[Int32] = Bind(
    @core.Name::new("y_1"),
    Apply(Variable(y), [Value(1), Variable(@core.Name::new("y_1"))]),
  )
  assert_true(result == expected)
}

///|
test "substitution composition agrees with sequential application" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let first : @substitution.Substitution[Int32] = @substitution.Substitution::singleton(
    x,
    Variable(y),
  )
  let second = @substitution.Substitution::singleton(y, Value(42))
  let term : @syntax.Term[Int32] = @syntax.Apply(@syntax.Variable(x), [
    @syntax.Variable(y),
  ])
  assert_true(first.then(second).apply(term) == second.apply(first.apply(term)))
}

///|
test "composition restores scope and retains entry order across overlaps" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let z = @core.Name::new("z")
  let w = @core.Name::new("w")
  let shadow : @syntax.Term[Int32] = Bind(x, Variable(x))
  let capture : @syntax.Term[Int32] = Bind(y, Apply(Variable(x), [Variable(y)]))
  let first = @substitution.Substitution::singleton(z, shadow)
    .set(x, capture)
    .set(w, Variable(x))
  let second : @substitution.Substitution[Int32] = @substitution.Substitution::singleton(
    x,
    Variable(y),
  ).set(y, Value(1))
  let result = first.then(second)
  assert_eq(result.to_array(), [
    (z, shadow),
    (x, second.apply(capture)),
    (w, Variable(y)),
    (y, Value(1)),
  ])
  let empty = @substitution.Substitution::empty()
  assert_eq(empty.then(first).to_array(), first.to_array())
  assert_eq(first.then(empty).to_array(), first.to_array())
}

///|
test "renaming embeds into substitution" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let substitution : @substitution.Substitution[String] = @substitution.from_renaming(
    [x],
    @core.Renaming::singleton(x, y),
  )
  assert_true(substitution.apply(@syntax.Variable(x)) == @syntax.Variable(y))
}

///|
test "freshening avoids names used only by nested binders" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let y1 = @core.Name::new("y_1")
  let term : @syntax.Term[Int32] = @syntax.Bind(
    y,
    @syntax.Bind(y1, @syntax.Variable(y)),
  )
  let result = @substitution.Substitution::singleton(x, @syntax.Variable(y)).apply(
    @syntax.Apply(@syntax.Variable(x), [term]),
  )
  let expected : @syntax.Term[Int32] = @syntax.Apply(@syntax.Variable(y), [term])
  assert_true(result == expected)
}

///|
test "capture avoidance skips a nested binder name during alpha conversion" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let y1 = @core.Name::new("y_1")
  let term : @syntax.Term[Int32] = @syntax.Bind(
    y,
    @syntax.Apply(@syntax.Variable(x), [@syntax.Bind(y1, @syntax.Variable(y))]),
  )
  let result = @substitution.Substitution::singleton(x, @syntax.Variable(y)).apply(
    term,
  )
  let expected : @syntax.Term[Int32] = @syntax.Bind(
    @core.Name::new("y_2"),
    @syntax.Apply(@syntax.Variable(y), [
      @syntax.Bind(y1, @syntax.Variable(@core.Name::new("y_2"))),
    ]),
  )
  assert_true(result == expected)
}

///|
test "fresh binders avoid the substitution domain" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let y1 = @core.Name::new("y_1")
  let v = @core.Name::new("v")
  let substitution : @substitution.Substitution[Int32] = @substitution.Substitution::singleton(
    x,
    @syntax.Variable(y),
  ).set(y1, @syntax.Variable(v))
  let term : @syntax.Term[Int32] = @syntax.Bind(
    y,
    @syntax.Apply(@syntax.Variable(x), [@syntax.Variable(y)]),
  )
  let expected : @syntax.Term[Int32] = @syntax.Bind(
    @core.Name::new("y_2"),
    @syntax.Apply(@syntax.Variable(y), [
      @syntax.Variable(@core.Name::new("y_2")),
    ]),
  )
  assert_true(substitution.apply(term) == expected)
}

///|
test "outer renamings, shadowed entries and shared siblings stay local" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let y1 = @core.Name::new("y_1")
  let y2 = @core.Name::new("y_2")
  let y11 = @core.Name::new("y_1_1")
  let z = @core.Name::new("z")
  let sub : @substitution.Substitution[Int32] = @substitution.Substitution::singleton(
    x,
    Variable(y1),
  ).set(z, Variable(y))
  let shared : @syntax.Term[Int32] = Bind(
    y,
    Apply(Variable(y1), [Variable(z), Variable(y)]),
  )
  let term : @syntax.Term[Int32] = Bind(
    y1,
    Apply(Variable(x), [Bind(x, shared), shared, Variable(y1)]),
  )
  // Inside Bind(x, ...), y_1 is no longer in the active range and the
  // outer binder has already been renamed to y_1_1. The next sibling
  // restores the entry for x, making y_1 unavailable again.
  let expected : @syntax.Term[Int32] = Bind(
    y11,
    Apply(Variable(y1), [
      Bind(x, Bind(y1, Apply(Variable(y11), [Variable(y), Variable(y1)]))),
      Bind(y2, Apply(Variable(y11), [Variable(y), Variable(y2)])),
      Variable(y11),
    ]),
  )
  assert_eq(sub.apply(term), expected)
}

///|
test "a shadowing binder suspends and restores an outer fresh name" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let y1 = @core.Name::new("y_1")
  let term : @syntax.Term[Int32] = Bind(
    y,
    Apply(Bind(y, Variable(y)), [Bind(x, Variable(x)), Variable(y), Variable(x)]),
  )
  let expected : @syntax.Term[Int32] = Bind(
    y1,
    Apply(Bind(y, Variable(y)), [
      Bind(x, Variable(x)),
      Variable(y1),
      Variable(y),
    ]),
  )
  let sub = @substitution.Substitution::singleton(x, @syntax.Term::Variable(y))
  assert_eq(sub.apply(term), expected)
}

///|
test "substitution to_array returns a copy" {
  let x = @core.Name::new("x")
  let s : @substitution.Substitution[Int32] = @substitution.Substitution::singleton(
    x,
    Value(1),
  )
  let entries = s.to_array()
  entries.push((x, Value(2)))
  entries[0] = (x, Value(3))
  let v : @syntax.Term[Int32] = Variable(x)
  assert_eq(s.length(), 1)
  assert_true(s.apply(v) == Value(1))
  assert_true(s.then(@substitution.Substitution::empty()).apply(v) == Value(1))
  assert_true(s.to_array() == [(x, Value(1))])
}

///|
test "substitution length counts each variable once" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let s : @substitution.Substitution[Int32] = @substitution.Substitution::empty()
    .set(x, Value(1))
    .set(y, Value(2))
    .set(x, Value(3))
  assert_eq(s.length(), 2)
  assert_true(s.to_array() == [(x, Value(3)), (y, Value(2))])
  assert_eq(s.without(x).length(), 1)
  assert_eq(s.restrict(@hashset.HashSet([y])).length(), 1)
}

///|
test "generic substitution to_array returns a copy" {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let s : @substitution.GenericSubstitution[Int32] = @substitution.GenericSubstitution::singleton(
    x, 1,
  ).set(y, 2)
  let entries = s.to_array()
  entries.push((x, 4))
  entries[0] = (x, 5)
  assert_eq(s.length(), 2)
  assert_true(s.get(x) == Some(1))
  assert_true(s.to_array() == [(x, 1), (y, 2)])
}
