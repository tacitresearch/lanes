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

/-- The instance's memory is the mirror's under `cfg`, and holds `breaker` and `cache`. -/
abbrev Holds (cfg : MemConfig) (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    (breaker : Mem.Breaker.State) (cache : List (Mem.Cache.Entry String ByteArray)) : Prop :=
  lb.memory = ⟨MemState, memory cfg, ⟨breaker, cache⟩⟩

/-- **A name that is no key of the bucket is no file**: the handler answers `noFile` and leaves
the instance as it was, its memory and the bucket untouched. -/
theorem file_not_key (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {name : String} {now_ms : Nat} (hkey : S3.Key.of? name = none) :
    lb.runProgram (HandlerM.run (file name now_ms)) = (lb, .ok noFile) := by
  simp [file, hkey]

/-- **A file in the cache is served with no call**: run in `Loopback` on an instance whose cache
holds `e` for `name` at `now_ms`, the handler answers with its bytes, marked as the cache's, and
asks the bucket nothing. -/
theorem file_cached (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cfg : MemConfig} {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {key : S3.Key} {now_ms : Nat} {e : Mem.Cache.Entry String ByteArray} (hmem : Holds cfg lb breaker cache)
    (hkey : S3.Key.of? name = some key)
    (hhit : (Mem.Cache.live now_ms cache).find? (·.key == name) = some e) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok (served e.value "hit") ∧ run.1.nextCall = lb.nextCall ∧ run.1.outside = lb.outside := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp [file, memory, hkey, hhit]

/-- **While the breaker is open, a file not in the cache is refused with no call**: run in
`Loopback` on an instance whose breaker is shut at `now_ms` and whose cache holds nothing for
`name` then, the handler answers `shut`, and asks the bucket nothing. -/
theorem file_refused_while_open (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cfg : MemConfig} {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {key : S3.Key} {now_ms : Nat} (hmem : Holds cfg lb breaker cache) (hkey : S3.Key.of? name = some key)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hshut : breaker.Shut now_ms) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok shut ∧ run.1.nextCall = lb.nextCall ∧ run.1.outside = lb.outside := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp [file, memory, hkey, hmiss, Mem.Breaker.allow_shut hshut]

/-- **While the breaker is not open, a file not in the cache is read from the bucket**: run in
`Loopback` on an instance whose breaker is not shut at `now_ms` and whose cache holds nothing for
`name` then, the handler makes one call. -/
theorem file_calls_when_allowed (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cfg : MemConfig} {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {key : S3.Key} {now_ms : Nat} (hmem : Holds cfg lb breaker cache) (hkey : S3.Key.of? name = some key)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hopen : ¬ breaker.Shut now_ms) :
    (lb.runProgram (HandlerM.run (file name now_ms))).1.nextCall = lb.nextCall + 1 := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp [file, memory, hkey, hmiss, Mem.Breaker.allow_open hopen]
  repeat' split
  all_goals simp

/-- **A file the bucket answers with closes the breaker and is kept in the cache when it is small
enough**: run in `Loopback` on an instance whose breaker lets a call go at `now_ms` and whose cache
holds nothing for `name` then, when the bucket answers with `body`, the handler serves it, the
breaker the call left is closed with no failure counted, and the cache holds `body` under `name`
unless it is larger than `cacheable_bytes`. -/
theorem file_answered (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cfg : MemConfig} {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {key : S3.Key} {now_ms : Nat} {body : ByteArray} (hmem : Holds cfg lb breaker cache)
    (hkey : S3.Key.of? name = some key)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hopen : ¬ breaker.Shut now_ms)
    (hfound : (lb.outside.step (.call ⟨lb.nextCall, get_ms, .get key⟩)).1 = .answer (.object body)) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok (served body "miss") ∧
      Holds cfg run.1
        { (Mem.Breaker.step cfg.breaker breaker (.allow now_ms)).2 with phase := .closed 0 }
        (if body.size ≤ cacheable_bytes then
          (Mem.Cache.step cfg.cache (Mem.Cache.live now_ms cache) (.put now_ms name body)).2
        else Mem.Cache.live now_ms cache) := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp only at hfound
  by_cases hsize : body.size ≤ cacheable_bytes <;>
    simp [file, memory, hkey, hmiss, Mem.Breaker.allow_open hopen, hfound, hsize, Holds,
      Mem.Breaker.report_answered (Mem.Breaker.allow_open_phase hopen)]

/-- **The bucket's refusal is an answer**: run as in `file_answered`, when the bucket answers
`refused`, the handler answers `refused`, and the breaker the call left is closed with no failure
counted, the cache as the get left it. -/
theorem file_refused_by_bucket (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cfg : MemConfig} {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {key : S3.Key} {now_ms : Nat} (hmem : Holds cfg lb breaker cache) (hkey : S3.Key.of? name = some key)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hopen : ¬ breaker.Shut now_ms)
    (hrefused : (lb.outside.step (.call ⟨lb.nextCall, get_ms, .get key⟩)).1 = .answer .refused) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok refused ∧
      Holds cfg run.1
        { (Mem.Breaker.step cfg.breaker breaker (.allow now_ms)).2 with phase := .closed 0 }
        (Mem.Cache.live now_ms cache) := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp only at hrefused
  simp [file, memory, hkey, hmiss, Mem.Breaker.allow_open hopen, hrefused, Holds,
    Mem.Breaker.report_answered (Mem.Breaker.allow_open_phase hopen)]

/-- **The calls in a row the bucket does not answer open the breaker**: run in `Loopback` on an
instance whose breaker has counted one failure fewer than its threshold (`failures`, at least one)
and whose cache holds nothing for `name` at `now_ms`, when the bucket does not answer, the handler
answers `unanswered`, and the breaker is open, in a round of its own, until `open_ms` after the
call's deadline. -/
theorem file_unanswered_opens (lb : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp)
    {cfg : MemConfig} {breaker : Mem.Breaker.State} {cache : List (Mem.Cache.Entry String ByteArray)} {name : String}
    {key : S3.Key} {now_ms : Nat} (hmem : Holds cfg lb breaker cache)
    (hclosed : breaker.phase = .closed (cfg.breaker.threshold - 1)) (hkey : S3.Key.of? name = some key)
    (hmiss : (Mem.Cache.live now_ms cache).find? (·.key == name) = none)
    (hlost : (lb.outside.step (.call ⟨lb.nextCall, get_ms, .get key⟩)).1 = .unknown) :
    let run := lb.runProgram (HandlerM.run (file name now_ms))
    run.2 = .ok unanswered ∧
      Holds cfg run.1 ⟨breaker.round + 1, .opened (now_ms + get_ms + cfg.breaker.open_ms)⟩
        (Mem.Cache.live now_ms cache) := by
  cases lb; dsimp only [Holds] at hmem; subst hmem
  simp only at hlost
  have hopens : cfg.breaker.threshold ≤ cfg.breaker.threshold - 1 + 1 := by
    have := Mem.Breaker.threshold_pos cfg.breaker; omega
  simp [file, memory, hkey, hmiss, hlost, Holds, Mem.Breaker.allow_closed hclosed,
    Mem.Breaker.report_opens hclosed hopens]

end Mirror.Web

namespace Mirror

open Lanes Web

/-- What an instance's memory under `cfg` keeps within: the breaker's count of failures below its
threshold, and the cache at most `capacity` files. -/
def Bounded (cfg : MemConfig) (m : MemState) : Prop :=
  Mem.Breaker.Bounded cfg.breaker m.breaker ∧ m.cache.length ≤ cfg.cache.capacity

/-- **Each step of the mirror's memory keeps it within its bounds**, under every config it reads
at start. -/
theorem memory_preserves (cfg : MemConfig) : (memory cfg).Preserves (Bounded cfg) where
  init := ⟨Mem.Breaker.preserves_bounded.init, Mem.Cache.preserves_bounded.init⟩
  step
    | _, .breaker op, ⟨b, c⟩ => ⟨Mem.Breaker.preserves_bounded.step _ op b, c⟩
    | _, .cache op, ⟨b, c⟩ => ⟨b, Mem.Cache.preserves_bounded.step _ op c⟩

/-- **Every instance's memory stays within its bounds**: in every state of the model, on any
number of instances, under any config, requests, faults (crash, restart, unanswered call) and times
the clock moves to, the memory of each instance has its breaker's count below the threshold and at
most `capacity` files in its cache. -/
theorem memory_bounded (files : List (String × ByteArray)) (requests : List Http.Request)
    (instances : Nat) (faults : Check.Service.Faults) (cfg : MemConfig) (ticks : List Nat) :
    (Check.Service.model (service files requests instances faults cfg ticks)).toSpec.Invariant
      fun s => ∀ k, Bounded cfg ((service files requests instances faults cfg ticks).memOf s k) :=
  Check.Service.memInvariant _ (memory_preserves cfg)

end Mirror
