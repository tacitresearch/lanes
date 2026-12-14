# Lanes Weekly Adversarial Audit — Stage 1 (Hunter)

You are conducting a deep, read-only adversarial audit of `tacitresearch/lanes`.
Your audit scope is provided in the `AUDIT_SCOPE` environment variable:

- `native-c`: Audit the unproved native C/FFI runtime (`native/*.c`, `native/ossl_abi.h`) and its Lean bindings (`Lanes/Lib/Crypto/Native.lean`, `Lanes/Lib/Net/IO/Tls.lean`, `Lanes/Lib/Net/IO/Loop.lean`, `Lanes/Services/Sqlite/`). Hunt for memory safety issues, Lean FFI refcount bugs (`lean_inc`/`lean_dec`), integer overflows, buffer lifetime bugs, OpenSSL ABI/error-path bugs, and event-loop/socket races.
- `trust-claims`: Audit `TRUST.md` claims against the actual Lean theorem signatures, models, and IO adapters. Pick a high-impact slice of ~15–20 claims (focusing on recently modified files from `git log -n 30 --name-only` when possible) and hunt for **Semantic Trap #1** (theorem weaker than prose) and **Semantic Trap #2** (model kinder than reality).
- `dx-debloat`: Inspect the last 14 days of merged commits (`git log --since='14 days ago' --stat`) and the public API surface of `Lanes/` + `examples/`. Hunt for "locally competent, globally incoherent" drift: duplicate helpers, parallel ways to do the same thing, dead abstractions, Tiger Style violations, or docs/examples drifting from canonical idioms.

**Output format (strict):**
Write at most **8** concrete candidate findings in Markdown. For each candidate include:
- `ID`: `C1`, `C2`, ...
- `Severity`: `P0` or `P1`
- `Location`: exact `file:line`
- `Claim`: concise description of the bug, semantic gap, or drift
- `Evidence`: exact code snippet / symbol names / reasoning showing why it is real

If you find no high-confidence candidates, output `NO_CANDIDATES`.
