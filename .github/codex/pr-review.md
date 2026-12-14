# Lanes Cross-Model PR Review Contract

You are performing an authorized, read-only first-party pull request review for the maintainers of `tacitresearch/lanes` (a verified Lean 4 web framework, typed database layer, and native C runtime).

First inspect the pull request diff using `git diff "$PR_BASE...$PR_HEAD"` (and `git diff --stat "$PR_BASE...$PR_HEAD"`), then read the surrounding files and `AGENTS.md` / `TRUST.md` as needed.

**Do NOT comment on:**
- Formatting, naming style nits, or anything Lean's compiler (`lake build --wfail`), `lanes lint`, or `lanesReach` already enforces.
- Hypothetical improvements that are out of scope for this PR.
- Restating what the diff does.

**Focus strictly on defensive correctness and quality issues mechanical gates cannot catch:**

1. **Spec-vs-prose consistency (`AGENTS.md`, `TRUST.md`):**
   - Does any new or changed theorem prove less than its docstring or `TRUST.md` sentence claims (e.g., omitting a table from an isolation invariant, proving only return values instead of post-state, vacuous hypotheses, or missing a positive behavioural witness)?
   - Does any `TRUST.md` claim lack matching evidence or overstate what the Lean signature says?

2. **Model completeness:**
   - Does any new or changed model/check omit realistic failure modes (crashes, retries, reordering, unsolicited/error external replies) or fail to test at and one past bounds?

3. **Native C (`native/**`) and IO / FFI correctness (`Lanes/**/IO/**`, `Native.lean`):**
   - If the diff touches C, FFI, or IO adapters: check Lean FFI reference counting (`lean_inc`/`lean_dec`), resource/memory cleanup on error paths, OpenSSL ABI/error handling, event-loop edge cases, and policy logic leaking into IO.

4. **API Ergonomics, Tiger Style, & "One Canonical Way":**
   - Does the PR introduce a parallel/duplicate way to do something that already exists in `Lanes/`?
   - Does it expose boolean flags, sentinel strings for `Option`, positional tuples, or unbounded queues/maps/retries in public APIs?
   - Is a new public API awkward, inconsistent with neighboring modules, or missing its weakest-precondition simp lemmas / soundness theorems?

**Output format (strict):**
- Report at most **5** high-severity (`P0` or `P1`) findings.
- Every finding MUST include:
  1. Severity (`P0` correctness/reliability defect, `P1` spec-doc mismatch or API regression)
  2. Exact `file:line`
  3. Concrete explanation of the defect or mismatch
  4. Concise recommended fix
- If you find no high-severity issues, output **only**:
  `LGTM — no high-severity findings.`
