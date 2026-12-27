///|
test "infer 1024 consecutive redexes on one spine" (b : @bench.T) {
  let sig = @stlc.Signature::empty()
  let ctx = @stlc.TypeContext::empty()
  let term = spine(
    deep_lambda(1024, tm_var("x0")),
    Array::make(1024, unit_term()),
  )
  b.bench(fn() { b.keep(@stlc.infer(sig, ctx, term)) })
}

///|
test "normalize 256 redexes shadowing a trailing variable" (b : @bench.T) {
  let sig = @stlc.Signature::empty()
  let a = base("A")
  let ctx = @stlc.TypeContext::empty().extend_with(@core.Name::new("x"), a)
  let mut head = lam("y", tm_var("y"))
  for _ in 0..<256 {
    head = lam("x", head)
  }
  let args = Array::make(256, unit_term())
  args.push(tm_var("x"))
  let term = spine(head, args)
  b.bench(fn() { b.keep(@stlc.normalize_eta_long(sig, ctx, term, a)) })
}

///|
test "check 4096 neutral arguments" (b : @bench.T) {
  let sig = @stlc.Signature::empty()
  let ty = @stlc.Ty::Unit
  let ctx = @stlc.TypeContext::empty().extend_with(
    @core.Name::new("f"),
    deep_arrow(4096, ty, ty),
  )
  let term = spine(tm_var("f"), Array::make(4096, unit_term()))
  b.bench(fn() { b.keep(@stlc.check(sig, ctx, term, ty)) })
}
