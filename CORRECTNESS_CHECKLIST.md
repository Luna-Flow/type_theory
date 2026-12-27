# Correctness Checklist

Last audited: 2026-10-09

| Area | Status | Evidence | Contract |
| --- | --- | --- | --- |
| Named free variables | Correct | nested binder tests | bound occurrences are excluded |
| Alpha-equivalence | Correct | shadowing, QuickCheck reflexivity on `Int` payloads, `NaN` payload test (#15) | binder names are irrelevant; payloads are compared with `T`'s `==`, so the relation is an equivalence exactly when that `==` is |
| Named substitution | Correct | nested binder, range, domain collision regressions | simultaneous and capture-avoiding |
| Generic AST substitution | Correct | downstream adapter tests | inserted replacements are not revisited |
| Structured reduction | Correct | path and trace tests; n-ary versus curried spine regression and lockstep property test for every strategy (#11); 100,000-level head, argument and binder tests on every backend (#13) | one call contracts at most one redex; `ApplicativeOrder` reads spines curried; traversals use a constant host stack |
| Named/De Bruijn conversion | Correct | both round-trip laws | named round trip is alpha-equivalent |
| De Bruijn scope | Correct | dangling and negative index tests, reducer scope regressions (#3, #16) | invalid indices return `ScopeError`; `reduce_once` and `normalize` validate their input before any step |
| Shift and instantiation | Correct | nested binder beta tests, downward-shift capture regressions (#9), negative cutoff regressions (#10) | standard cutoff-based shifting; a free index that would fall below the cutoff returns `NegativeShift`; a negative cutoff returns `NegativeCutoff` |
| De Bruijn small-step | Correct | path, normalization and empty-application tests (#2) | leftmost-outermost beta; `Apply(h, [])` is read as `h` |
| UTLC untyped NbE | Correct within fuel contract | small-step agreement, lazy argument, Omega tests, 30M-unit divergence tests on every backend and exact-cost tests (#12) | beta-normalization may exhaust fuel; evaluation and readback use a constant host stack |
| STLC bidirectional typechecking | Correct | typing, rejection, shadowing and trailing-argument capture tests (#1); checking-mode redex tests on curried and flat spines, nested redexes, capture and ill-typed variants (#8); 100,000-level term and type tests on every backend (#13) | inference is syntax-directed and lambdas check against arrows; a redex is typed in either mode by inferring its first argument, and a checked redex checks the rest of its spine against the expected type; trailing arguments retain their original contexts; checking uses a constant host stack |
| STLC typed eta-long NbE | Correct | eta-expansion, open neutral, beta/eta, curried redex spine tests (#7), and redexes returning a lambda (#8); 100,000-level term and type tests on every backend (#13); typed-plan deep-argument regressions and 43,120 bounded baseline comparisons per backend (#27) | well-typed STLC terms normalize by type-directed readback; accepts exactly the terms `check` accepts; evaluation and readback use a constant host stack |
| Custom AST integration | Contract tested | mock downstream AST | domain canonicalization remains downstream |

## Known Boundaries

- `Term[T]` assumes `T` is closed with respect to shared names.
- `Debug`/`Repr` of deeply nested terms, types and errors is recursive and can
  overflow the host stack; the #13 contract covers the algorithms, not derived
  formatting (#28).
- Public `check`, `infer` and `normalize_eta_long` share one typing machine
  (#32). Only normalization records a plan. Each argument retains the
  context of its source and uses the matching environment prefix at runtime.
- `normalize_eta_long` builds a private typed plan during checking and executes
  it without repeating inference (#27). This removes the nested argument
  suffix traversals, but is not a linear-time guarantee for arbitrary STLC
  terms. Context lookups, copying branched environment prefixes and
  readback can still be expensive, and normalization can expand the output.
- `alpha_equal` is the payload equality lifted through binders. With a
  non-reflexive `==`, such as `Double` with `NaN`, a term is not alpha-equal
  to itself.
- UTLC NbE is not total; `FuelExhausted` is expected for divergent terms.
- Generic rewrite traversal currently provides pre-order single-step semantics;
  additional strategies must preserve the one-redex contract.
- STLC operational normalization remains step-bounded because it intentionally
  reuses the UTLC named lambda reducer as the reference semantics.
- STLC v1 covers only simply typed lambda calculus with `Unit`, base types,
  arrows, and typed constants from a signature.
- UTLC NbE reads applications back as unary `Apply` nodes, while the De Bruijn
  small-step reducer keeps n-ary spines; agreement holds after spine
  flattening.
- The small-step reducers keep empty applications `Apply(h, [])`. Eta
  normalizing the beta normal form agrees with `@lambda.normalize` only after
  they are erased, and only for terms with unary spines (#16).
- STLC typed NbE is eta-long for arrow types only; the eta law for `Unit` is
  not implemented.

## Performance regression coverage

- Named substitution checks exact fresh names across shadowing and shared
  siblings and handles 100,000 consecutive capturing binders. Composition
  checks scope restoration and insertion order for overlapping domains.
- De Bruijn instantiation is compared with lift, substitute and lower on
  open, closed and invalid terms, including overflow and first-error order.
  Named and De Bruijn reduction agree on repeated captures under a binder.
- STLC tests cover 100,000 consecutive redexes with a free trailing
  variable, closures in trailing arguments and nested redexes. The bounded
  comparison in `tools/verify_stlc_plan.py` checks types, exact outputs and
  errors against the frozen implementation.

## Known Issues

Open:

Deep `Debug` formatting (#28) remains unresolved. The algorithmic stack-safety
contract of #13 does not cover formatting.

Fixed on 2026-10-09:

- Deep terms overflowed the stack in `rewrite`, `eval`, `utlc/lambda` and
  `stlc` on JS and wasm backends (#13). Traversals, checker continuations,
  typed NbE evaluation/readback and deep type equality now use explicit heap
  stacks. Tests cover 100,000 levels on JS, wasm, wasm-gc and native. The
  recursive `Debug`/`Repr` implementations are outside this guarantee.
- STLC redex inference typed the trailing arguments `a2 ... an` of
  `(λx. b) a1 a2 ... an` with the parameter `x` in scope, so `check` accepted
  `(λx. λy. y) () x` at `Unit` under `x : B` (#1). The trailing arguments now
  keep their original contexts.
- Empty applications `Apply(h, [])` hid a redex from the small-step reducers
  while NbE read them as `h` (#2). All normalizers now read them as `h`;
  `stlc` rejects them anywhere in a spine.
- `@debruijn.reduce_once` and `@debruijn.normalize` did not validate scope
  (#3). Both now return `ScopeFailure` for ill-scoped input.
- `@debruijn.shift` with a negative `delta` moved a free index below the
  cutoff, where an enclosing binder captured it: `shift(Bind(Bound(1)), -1, 0)`
  returned `Ok(Bind(Bound(0)))` (#9). It now returns `NegativeShift`.
- `@debruijn.shift` accepted a negative cutoff, so indices bound inside the
  term were shifted as if free: `shift(Bind(Bound(0)), 1, -1)` returned
  `Ok(Bind(Bound(1)))` (#10). It now returns `NegativeCutoff` for any
  negative cutoff.
- STLC typed NbE typed a redex head without flattening the spine, so
  `normalize_eta_long` rejected `((λx. λy. y) ()) x` and
  `(λx. (λy. λz. z) x) () v`, which `check` accepts, with `CannotInferLambda`
  (#7). The evaluator now flattens the spine and follows redex bodies as
  `infer` does.
- STLC `check` had no checking-mode redex rule, so it rejected
  `(λx. λy. y) ()` at `Unit -> Unit` and `f ((λx. λy. y) ())` at `A` under
  `f : (A -> A) -> A` with `CannotInferLambda` (#8). A checked redex now
  infers its first argument and checks the rest of its spine against the
  expected type; `normalize_eta_long` accepts the same terms.
- `ApplicativeOrder` tried every argument of an n-ary spine before the
  application, so `Apply(λx. b, [a1, a2])` reduced inside `a2` before the
  redex `(λx. b) a1` that the nested encoding contracts first (#11). It now
  follows the curried reading and takes the same steps on both encodings.
- UTLC NbE overflowed the host stack on js, wasm and wasm-gc instead of
  returning `FuelExhausted` when a divergent term was given a large budget
  (#12). Evaluation and readback now keep pending work on a heap stack, so the
  host stack no longer grows with the fuel spent.
- Public array fields let callers mutate values documented as immutable: a
  blackbox caller could push a second entry for a name onto a substitution, so
  `s` and `s.then(empty)` disagreed (#14). The types that hold arrays are now
  abstract and return copies, so their values cannot change after they are
  built.
