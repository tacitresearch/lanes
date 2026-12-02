# Trusted code

Everything in this application that is trusted rather than proved (Lanes rule 5.5): each file
with `axiom`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `panic!`, `unreachable!`,
`native_decide` or `bv_decide`, listed as `` `path/to/File.lean`, N lines `` with a reason and a
test that exercises it (`lanes lint --fix` updates line counts). `lanes lint` fails on any that
is not listed here.

Nothing yet. The Lanes runtime and adapters this application runs on are listed in Lanes' own
`TRUSTED.md`.
