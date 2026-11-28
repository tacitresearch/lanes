# expenses

Groups of people who share costs, each group an actor that keeps what every member is owed, in
exact rationals. A member records an expense they paid, split equally among some members, or a
payment to another; anyone asks for the balances, and for the payments that settle the group up.

It is the example whose proofs use Mathlib. Lanes requires no Mathlib (D112); an application may,
for its own proofs. Here the lakefile requires `mathlib` at the tag made for Lanes' toolchain
(`lean-toolchain`), the proofs in `Expenses/Proofs/` import it, and the program that runs does
not: `Expenses.lean`, `Expenses/Web.lean`, `Main.lean` and `Check.lean` import Lanes and Lean
core only (rule 1.6, lint `layering`).

```bash
cd examples/expenses
lake exe cache get   # Mathlib's built files, about 7 GB in .lake/packages; never build Mathlib
lake build           # the app, the front and the proofs
lake test            # the model checks and the front's tests
lake exe expenses    # serve it on http://127.0.0.1:8080
```

Mathlib's cache keeps its downloads in `~/.cache/mathlib`, or in `MATHLIB_CACHE_DIR` when that is
set (CI keeps it in `.lake/mathlib-cache`). Mathlib's tag and Lanes' toolchain move together:
when `lean-toolchain` changes, the `rev` in `lakefile.toml` changes to Mathlib's tag of the same
name, and `lake update` is run here.

**Why Mathlib.** What the proofs say is arithmetic over sums: an expense split among a set of
members adds its amount to one balance and takes a share from each sharer, so the sum is kept
only if the shares add up to the amount, a card times a quotient in a field. Mathlib has the
lemmas (`Finset.sum_ite`, `Finset.sum_const`, `Finset.sum_ite_eq`, `Finset.card_erase_of_mem`)
and the tactics (`field_simp`, `linarith`) for that. `Expenses/Proofs/Bridge.lean` moves Lanes'
own sum over every value of a type (`Lanes.Enum.sum`) into Mathlib's `Finset` sum, and
`Lanes.Bag` into `Multiset` (`Lanes.Bag.equivMultiset`), for an application whose specs use
bags.

One thing to know: Lanes' `::ₘ` (on bags) and Mathlib's (on multisets) are both open in a file
that opens `Lanes` and imports Mathlib, and since a bag and a multiset are the same quotient of
lists, Lean cannot choose between them. Write `Bag.cons` or `Multiset.cons` there.

**The balances last only until the process restarts.** A group is an actor, and an actor's state
is a cache of its process (rule 3.10). An application whose data must outlive the process keeps
it in PostgreSQL, as `examples/todo-db` and `examples/rookery` do. This one stays in memory so
that it shows Mathlib in an application's proofs and nothing else.

## The claims

| Claim | Where |
| --- | --- |
| The shares of an expense add up to what was paid | `Expenses.sum_share`, `Expenses/Proofs.lean`; gate `Expenses/Proofs/Axioms.lean` |
| In every reachable state, under every environment model, restarts included, each group's balances add up to zero | `Expenses.balanced` (from `Expenses.Group.balanced` and `System.invariant_of_actor`) |
| Paying as the settle-up plan says leaves every member square, in every reachable state | `Expenses.settle_plan`, `Expenses.settles` |
| The plan has at most one payment fewer than there are members | `Expenses.length_plan_le` |
| The same, and that the checker's witnesses (a balance in parts of a cent, a payment to oneself refused) are reached, for one group of three and every order of four requests | `Check.lean`, run by `lake test` |
| Through the front, an expense split three ways shows exact thirds, and the plan, paid, squares the group | `Check.lean`, with `Http.Loopback` |
