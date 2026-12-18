import Lanes.Proofs
import Mirror.Model

/-! The theorems of the mirror's router: what `Web.file` answers in `Loopback` from what the
instance's memory holds, and that every instance's memory stays within its bounds in every state
of the model. -/

namespace Mirror.Web

open Lanes Lanes.Http

/-- **No two routes answer one request or share a name**: what a server checks before it starts,
proved, so a route copied under a name already there does not build. -/
theorem router_routesDisjoint : router.routesDisjoint = true := rfl

/-- The instance's memory holds `breaker` and `cache`. -/
abbrev Holds (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    (breaker : Mem.Breaker.State) (cache : List (Mem.Cache.Entry String ByteArray)) : Prop :=
  lb.memory = ⟨MemState, memory, (breaker, cache)⟩

/-- **A file in the cache is served with no call**: run in `Loopback` on an instance whose cache
holds `e` for `name` at `now_ms`, the handler answers with its bytes, marked as the cache's, and
asks the bucket nothing. -/
theorem file_cached (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {now_ms : Nat} {e : Mem.Cache.Entry String ByteArray} (hmem : Holds lb breaker cache)
    (hhit : (Mem.Cache.live now_ms cache).find? (·.key == name) = some e) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok (served e.value "hit") ∧ run.1.nextCall = lb.nextCall ∧ run.1.outside = lb.outside := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp [file, memory,
    hhit]

/-- **While the breaker is open, a file not in the cache is refused with no call**: run in
`Loopback` on an instance whose breaker is shut at `now_ms` and whose cache holds nothing for
`name` then, the handler answers `shut`, and asks the bucket nothing. -/
theorem file_refused_while_open (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {now_ms : Nat} (hmem : Holds lb breaker cache)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hshut : breaker.Shut now_ms) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok shut ∧ run.1.nextCall = lb.nextCall ∧ run.1.outside = lb.outside := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp [file, memory,
    hmiss, Mem.Breaker.allow_shut hshut]

/-- **While the breaker is not open, a file not in the cache is read from the bucket**: run in
`Loopback` on an instance whose breaker is not shut at `now_ms` and whose cache holds nothing for
`name` then, the handler makes one call. -/
theorem file_calls_when_allowed (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {now_ms : Nat} (hmem : Holds lb breaker cache)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hopen : ¬ breaker.Shut now_ms) :
    (lb.runProgram (HandlerM.run (file name now_ms))).1.nextCall = lb.nextCall + 1 := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp [file, memory,
    hmiss, Mem.Breaker.allow_open hopen]
  repeat' split
  all_goals simp

/-- **A file the bucket answers with closes the breaker and is kept in the cache when it is small
enough**: run in `Loopback` on an instance whose breaker lets a call go at `now_ms` and whose cache
holds nothing for `name` then, when the bucket answers with `body`, the handler serves it, the
breaker is closed with no failure counted, and the cache holds `body` under `name` unless it is
larger than `cacheable_bytes`. -/
theorem file_answered (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {now_ms : Nat} {body : ByteArray} (hmem : Holds lb breaker cache)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hopen : ¬ breaker.Shut now_ms)
    (hfound : (lb.outside.step (.call ⟨lb.nextCall, get_ms, .get name⟩)).1 = .answer (.object body)) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok (served body "miss") ∧
      Holds run.1 (.closed 0)
        (if body.size ≤ cacheable_bytes then
          (Mem.Cache.step cacheConfig (Mem.Cache.live now_ms cache) (.put now_ms name body)).2
        else Mem.Cache.live now_ms cache) := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp only at hfound
  by_cases hsize : body.size ≤ cacheable_bytes <;>
    simp [file, memory, hmiss, Mem.Breaker.allow_open hopen, hfound, hsize, Holds]

/-- **The calls in a row the bucket does not answer open the breaker**: run in `Loopback` on an
instance whose breaker has counted one failure fewer than `breakerConfig.failures` and whose cache
holds nothing for `name` at `now_ms`, when the bucket does not answer, the handler answers
`unanswered`, and the breaker is open until `open_ms` from now. -/
theorem file_unanswered_opens (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cache : List (Mem.Cache.Entry String ByteArray)} {name : String} {now_ms : Nat}
    (hmem : Holds lb (.closed (breakerConfig.failures - 1)) cache)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hlost : (lb.outside.step (.call ⟨lb.nextCall, get_ms, .get name⟩)).1 = .unknown) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok unanswered ∧
      Holds run.1 (.opened (now_ms + breakerConfig.open_ms)) (Mem.Cache.live now_ms cache) := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp only at hlost
  have hopens : breakerConfig.threshold ≤ breakerConfig.failures - 1 + 1 := by
    rw [Mem.Breaker.threshold_of_pos (by decide)]; decide
  simp [file, memory, hmiss, hlost, Holds, Mem.Breaker.report_opens hopens]

end Mirror.Web

namespace Mirror

open Lanes Web

/-- What an instance's memory keeps within: the breaker's count of failures below
`breakerConfig.failures`, and the cache at most `cacheConfig.capacity` files. -/
def Bounded (m : MemState) : Prop :=
  Mem.Breaker.Bounded breakerConfig m.1 ∧ m.2.length ≤ cacheConfig.capacity

/-- Each step of the mirror's memory keeps it within its bounds. -/
theorem memory_preserves : memory.Preserves Bounded :=
  Mem.Preserves.both Mem.Breaker.preserves_bounded Mem.Cache.preserves_bounded

/-- **Every instance's memory stays within its bounds**: in every state of the model, on any
number of instances, under any requests and faults (crash, restart, unanswered call), the memory
of each instance has its breaker's count below the threshold and at most `capacity` files in its
cache. -/
theorem memory_bounded (files : List (String × ByteArray)) (requests : List Http.Request)
    (instances : Nat) (faults : Check.Service.Faults) :
    (Check.Service.model (service files requests instances faults)).toSpec.Invariant
      fun s => ∀ k, Bounded ((service files requests instances faults).memOf s k) :=
  Check.Service.memInvariant _ memory_preserves

end Mirror
