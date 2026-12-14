# Code outside the proofs

Everything in this application that cannot be proved and is tested instead: each file
with `axiom`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `panic!`, `unreachable!`,
`native_decide` or `bv_decide`, listed as `` `path/to/File.lean`, N lines `` with a reason and a
test that exercises it (`lanes lint --fix` updates line counts). `lanes lint` fails on any that
is not listed here.

Nothing yet. The Lanes runtime and adapters this application runs on are listed in Lanes' own
`TRUST.md`; the rows of `README.md`'s claims that begin "Not proved" say what rookery's proofs leave out.
