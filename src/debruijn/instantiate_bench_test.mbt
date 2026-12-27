///|
test "instantiate 256 copies of an open argument under a binder" (b : @bench.T) {
  let body : @debruijn.DbTerm[Int32] = Bind(
    Apply(Bound(0), Array::make(256, Bound(1))),
  )
  let argument = head_chain(512, Bound(0))
  b.bench(fn() { b.keep(@debruijn.instantiate(body, argument)) })
}

///|
test "normalize 256 nested identity applications" (b : @bench.T) {
  let id : @debruijn.DbTerm[Int32] = Bind(Bound(0))
  let mut term : @debruijn.DbTerm[Int32] = Value(1)
  for _ in 0..<256 {
    term = Apply(id, [term])
  }
  b.bench(fn() { b.keep(@debruijn.normalize(term, 256)) })
}
