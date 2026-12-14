# Lanes Weekly Code Quality & Correctness Review — Pass 1

You are performing a scheduled, authorized first-party code quality and correctness review for the maintainers of `tacitresearch/lanes` (inside our own CI workflow). This is strictly defensive maintenance to improve reliability, documentation accuracy, and API ergonomics.

Your review scope is provided in the `AUDIT_SCOPE` environment variable:

- `native-c`: Review our native C/FFI bindings (`native/*.c`, `native/ossl_abi.h`) and their Lean wrappers (`Lanes/Lib/Crypto/Native.lean`, `Lanes/Lib/Net/IO/Tls.lean`, `Lanes/Lib/Net/IO/Loop.lean`, `Lanes/Services/Sqlite/`) for defensive engineering defects: missing error-return checks, resource/file-descriptor leaks, Lean FFI reference-counting mismatches (`lean_inc`/`lean_dec`), unchecked allocation failures, OpenSSL header/API drift, or missing unit test coverage in `scripts/native-asan.py`. Focus purely on code correctness and defensive fixes.
- `trust-claims`: Review `TRUST.md` claims against the actual Lean theorem signatures, models, and IO adapters. Pick a slice of ~15–20 claims (focusing on recently modified files from `git log -n 30 --name-only` when possible) and check for documentation-vs-code mismatches: does any `TRUST.md` sentence overstate what its Lean theorem proves (e.g., omitting a table or post-state clause), or does a model omit fault cases or bounds documented in `TRUST.md`?
- `dx-debloat`: Review the last 14 days of merged commits (`git log --since='14 days ago' --stat`) and the public API surface of `Lanes/` + `examples/`. Look for maintainability and developer-experience drift: duplicate helpers, parallel ways to do the same thing, unused abstractions, Tiger Style violations (boolean flags, sentinel strings, unbounded collections), or docs/examples drifting from canonical idioms.

**Output format (strict):**
The VERY FIRST line of your output MUST be `CANDIDATES: <N>` where `<N>` is the integer count of findings (`0` to `8`).

If `<N>` is `0`, output nothing else after `CANDIDATES: 0`.
Otherwise, list up to **8** concrete findings in Markdown. For each finding include:
- `ID`: `C1`, `C2`, ...
- `Severity`: `P0` (correctness/reliability defect) or `P1` (spec-doc mismatch or API/DX regression)
- `Location`: exact `file:line`
- `Summary`: concise description of the defect or mismatch
- `Evidence`: exact symbol names / code reference and defensive fix recommendation
