import Lanes

/-!
# A chat room

The spec, the actor and its proofs. Each member is a WebSocket, known by the id its opening
request entered with. A line a member says is written to the room's feed in the store
(`Chat/Store.lean`). A member that joins is followed from the feed's head, read for it; the
instance's fan-out hands each line written after back as `heard`, and the room sends it to that
member. What the room tells the fan-out leaves its core in the order of its steps. So a line reaches every member of every instance that reads the
store, its sender included. The room holds at most `Config.members_max` members, and a member
that would be one more is refused.
-/

namespace Chat

open Lanes

abbrev ReqId := Nat

inductive Request where
  /-- A socket asks to join. -/
  | join (req : ReqId)
  /-- The member `socket` says a line. -/
  | say (req socket : ReqId) (line : String)
  /-- The member `socket` has gone. -/
  | leave (req socket : ReqId)
  /-- The sequence of the feed's last line, read for the member `socket`. -/
  | head (socket : ReqId) (seq : Nat)
  /-- A line of the feed, for the member `socket`. -/
  | heard (socket : ReqId) (line : String)
  /-- The member `socket` is to start again: what it was to be handed or to write did not reach
  where it was going. -/
  | drop (socket : ReqId)
  deriving DecidableEq, Repr, Hashable

inductive Reply where
  | accepted
  | full
  /-- The request is taken. -/
  | taken
  /-- A line for the member the output names. -/
  | line (text : String)
  | closed
  deriving DecidableEq, Repr, Hashable

inductive Out where
  /-- The answer to `req`, or what is sent to the member `req`. -/
  | reply (req : ReqId) (reply : Reply)
  /-- Write the line the member `socket` said to the feed. -/
  | publish (socket : ReqId) (line : String)
  /-- Read the sequence of the feed's last line, for the member `socket`. -/
  | readHead (socket : ReqId)
  /-- Hand the member `socket` the lines after `seq`. -/
  | follow (socket : ReqId) (seq : Nat)
  | unfollow (socket : ReqId)
  deriving DecidableEq, Repr, Hashable

structure Config where
  /-- Members at once; one more is answered `full` (rule 2.6). -/
  members_max : Nat := 100

abbrev sig : Signature := Server.sig Request Out

/-- The members, in the order they joined. -/
abbrev State := List ReqId

/-- The spec, and the implementation, as the `Server` behaviour runs it. -/
def service (config : Config) : Service sig.In sig.Out State where
  init := []
  step members
    | .join req =>
      if req ∈ members then (members, [])
      else if config.members_max ≤ members.length then (members, [.reply req .full])
      else (members ++ [req], [.reply req .accepted, .readHead req])
    | .say req socket line =>
      (members, .reply req .taken :: if socket ∈ members then [.publish socket line] else [])
    | .leave req socket => (members.erase socket, [.reply req .taken, .unfollow socket])
    | .head socket seq => (members, if socket ∈ members then [.follow socket seq] else [])
    | .heard socket line =>
      (members, [if socket ∈ members then .reply socket (.line line) else .unfollow socket])
    | .drop socket =>
      if socket ∈ members then (members.erase socket, [.reply socket .closed, .unfollow socket])
      else (members, [])

abbrev system (config : Config) : System sig :=
  Server.system (service config)

/-- The room stays within its bound and holds each member once. -/
def Bounded (config : Config) (members : State) : Prop :=
  members.length ≤ config.members_max ∧ members.Nodup

theorem step_bounded (config : Config) (members : State) (msg : Request)
    (h : Bounded config members) : Bounded config ((service config).step members msg).1 := by
  obtain ⟨hl, hn⟩ := h
  cases msg with
  | join req =>
    simp only [service]
    split
    · exact ⟨hl, hn⟩
    · split
      · exact ⟨hl, hn⟩
      · rename_i hm hf
        refine ⟨by simp; omega, ?_⟩
        exact List.nodup_append.2 ⟨hn, by simp, by simp only [List.mem_singleton]; rintro a ha b rfl rfl; exact hm ha⟩
  | say => exact ⟨hl, hn⟩
  | leave req socket =>
    exact ⟨Nat.le_trans (List.length_erase_le ..) hl, hn.erase _⟩
  | head => exact ⟨hl, hn⟩
  | heard => exact ⟨hl, hn⟩
  | drop socket =>
    simp only [service]
    split
    · exact ⟨Nat.le_trans (List.length_erase_le ..) hl, hn.erase _⟩
    · exact ⟨hl, hn⟩

theorem bounded (config : Config) :
    (Server.actor (service config)).Invariant (Bounded config) :=
  Actor.Inductive.invariant
    ⟨by simp [Server.actor, service, Bounded], fun _ s msg h => step_bounded config s msg h,
      fun _ _ h => h⟩

/-- A member that joins is accepted, and the feed's head is read for it. -/
theorem step_join (config : Config) (members : State) {req : ReqId}
    (hm : req ∉ members) (hf : members.length < config.members_max) :
    (service config).step members (.join req)
      = (members ++ [req], [.reply req .accepted, .readHead req]) := by
  simp [service, hm, Nat.not_le.2 hf]

/-- A member is handed the lines after the head read for it. -/
theorem step_head (config : Config) (members : State) {socket : ReqId} {seq : Nat}
    (h : socket ∈ members) :
    (service config).step members (.head socket seq) = (members, [.follow socket seq]) := by
  simp [service, h]

/-- A socket that left before its head was read is never followed. -/
theorem step_head_stranger (config : Config) (members : State) {socket : ReqId} {seq : Nat}
    (h : socket ∉ members) :
    (service config).step members (.head socket seq) = (members, []) := by
  simp [service, h]

/-- A line a member says is taken and written to the feed; nothing else is sent. -/
theorem step_say (config : Config) (members : State) {req socket : ReqId} {line : String}
    (h : socket ∈ members) :
    (service config).step members (.say req socket line)
      = (members, [.reply req .taken, .publish socket line]) := by
  simp [service, h]

/-- A line from a socket that is not a member is taken and written nowhere. -/
theorem step_say_stranger (config : Config) (members : State) {req socket : ReqId} {line : String}
    (h : socket ∉ members) :
    (service config).step members (.say req socket line) = (members, [.reply req .taken]) := by
  simp [service, h]

/-- A line of the feed is sent to the member it is for, and to nobody else. -/
theorem step_heard (config : Config) (members : State) {socket : ReqId} {line : String}
    (h : socket ∈ members) :
    (service config).step members (.heard socket line) = (members, [.reply socket (.line line)]) := by
  simp [service, h]

/-- A line for a socket that is not a member is sent to nobody, and the fan-out is told to stop
handing it lines. -/
theorem step_heard_stranger (config : Config) (members : State) {socket : ReqId} {line : String}
    (h : socket ∉ members) :
    (service config).step members (.heard socket line) = (members, [.unfollow socket]) := by
  simp [service, h]

/-- A member that leaves is no longer one, and the fan-out is told to stop handing it lines. -/
theorem step_leave (config : Config) (members : State) {req socket : ReqId}
    (h : members.Nodup) :
    socket ∉ ((service config).step members (.leave req socket)).1
      ∧ ((service config).step members (.leave req socket)).2 = [.reply req .taken, .unfollow socket] :=
  ⟨h.not_mem_erase, rfl⟩

/-- A member dropped is no longer one: its socket is closed, and the fan-out is told to stop
handing it lines. -/
theorem step_drop (config : Config) (members : State) {socket : ReqId}
    (hn : members.Nodup) (h : socket ∈ members) :
    (service config).step members (.drop socket)
      = (members.erase socket, [.reply socket .closed, .unfollow socket])
      ∧ socket ∉ members.erase socket := by
  exact ⟨by simp [service, h], hn.not_mem_erase⟩

end Chat
