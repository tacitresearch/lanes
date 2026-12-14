# Lanes Weekly Adversarial Audit — Stage 2 (Independent Disprover)

You are an independent, skeptical verifier. Another agent produced candidate audit findings in `/tmp/audit-candidates.md` for scope `AUDIT_SCOPE`.

**Your job is to try to DISPROVE every candidate** by reading the actual source files, tests, theorems, and `TRUST.md` in this repository.

Reject a candidate if:
- The cited code/invariant is actually handled elsewhere (e.g., by a caller, a Lean type/subtype, an existing guard, or a test).
- The claim misreads Lean 4 semantics, Lean FFI conventions, or `TRUST.md`'s explicit **Assumed** / **Not proved** / **limit** boundaries.
- The finding is a minor style preference rather than a concrete bug, soundness/spec gap, or meaningful API/architectural defect.

**Output format (strict):**
- If **zero** candidates survive disproval, output **only**: `NO_VERIFIED_FINDINGS`
- Otherwise, output a clean, concise GitHub issue body listing ONLY the verified survivors (each with `Severity`, `file:line`, verified root cause, concrete impact/counterexample, and recommended fix), followed by a 1-line summary of how many candidates were rejected.
