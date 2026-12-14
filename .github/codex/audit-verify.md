# Lanes Weekly Code Quality & Correctness Review — Pass 2 (Independent Verification)

You are performing the second, independent verification pass of our maintainers' scheduled first-party code quality review for `tacitresearch/lanes`.

Pass 1 wrote candidate code-quality findings to `/tmp/audit-candidates.md` for scope `AUDIT_SCOPE`.

**Your job is to independently check every candidate against the actual repository** (source files, tests, theorems, and `TRUST.md`) to filter out false positives before opening a maintainer tracking issue.

Drop a candidate if:
- The cited invariant or resource cleanup is already handled elsewhere (e.g., by a caller, a Lean type/subtype, an existing guard, or a test).
- The candidate misreads Lean 4 semantics, Lean FFI conventions, or `TRUST.md`'s explicit **Assumed** / **Not proved** / **limit** boundaries.
- The item is a minor style preference rather than a concrete correctness defect, spec-vs-doc mismatch, or meaningful API/DX regression.

**Output format (strict):**
The VERY FIRST line of your output MUST be `VERIFIED_FINDINGS: <N>` where `<N>` is the integer count of confirmed findings that survived verification.

If `<N>` is `0`, output nothing else after `VERIFIED_FINDINGS: 0`.
Otherwise, follow the first line with a clean, concise GitHub issue body listing ONLY the confirmed findings (each with `Severity`, `file:line`, verified root cause, and recommended defensive fix), followed by a 1-line note of how many Pass 1 candidates were filtered out.
