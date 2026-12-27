///|
test "substitute under 256 capturing binders" (b : @bench.T) {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let mut term : @syntax.Term[Int32] = Variable(x)
  for _ in 0..<256 {
    term = Bind(y, Apply(Variable(y), [term]))
  }
  let sub = @substitution.Substitution::singleton(x, Variable(y))
  b.bench(fn() { b.keep(sub.apply(term)) })
}

///|
test "substitute 512 variables in a wide application" (b : @bench.T) {
  let mut sub : @substitution.Substitution[Int32] = @substitution.Substitution::empty()
  let args : Array[@syntax.Term[Int32]] = []
  for i in 0..<512 {
    let name = @core.Name::new("x" + i.to_string())
    sub = sub.set(name, Value(i))
    args.push(Variable(name))
  }
  let term : @syntax.Term[Int32] = Apply(Value(0), args)
  b.bench(fn() { b.keep(sub.apply(term)) })
}

///|
test "substitute a large argument into an identity body" (b : @bench.T) {
  let x = @core.Name::new("x")
  let arg : @syntax.Term[Int32] = Apply(
    Variable(x),
    Array::make(4096, Value(1)),
  )
  let sub = @substitution.Substitution::singleton(x, arg)
  let term : @syntax.Term[Int32] = Variable(x)
  b.bench(fn() { b.keep(sub.apply(term)) })
}

///|
test "substitute under 4096 non-capturing binders" (b : @bench.T) {
  let x = @core.Name::new("x")
  let y = @core.Name::new("y")
  let mut term : @syntax.Term[Int32] = Variable(x)
  for _ in 0..<4096 {
    term = Bind(y, term)
  }
  let sub = @substitution.Substitution::singleton(x, Value(1))
  b.bench(fn() { b.keep(sub.apply(term)) })
}

///|
test "compose two overlapping substitutions of 512 entries" (b : @bench.T) {
  let mut first : @substitution.Substitution[Int32] = @substitution.Substitution::empty()
  let mut second : @substitution.Substitution[Int32] = @substitution.Substitution::empty()
  for i in 0..<512 {
    let x = @core.Name::new("x" + i.to_string())
    let y = @core.Name::new("x" + (i + 256).to_string())
    first = first.set(x, Variable(y))
    second = second.set(y, Value(i))
  }
  b.bench(fn() { b.keep(first.then(second)) })
}
