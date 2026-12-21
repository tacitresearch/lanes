/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Check.Lasso
import Lanes.Check.SearchSound
import Lanes.Web.Http.Conn
import Lanes.Web.Http.Router.Serving

/-! State needed by the next step. A lost update here can leave a live test waiting forever. -/

namespace LanesTests.Progress

open Lanes Lanes.Check Lanes.Http Lanes.Db
open Lanes.Runtime (ReqId)

/-- The next visit can find the state just stored, even if that filled the graph. -/
theorem indexed {S L : Type} [BEq S] [EquivBEq S] [Hashable S] (g : Graph S L)
    (index : Std.HashMap (Hashed S) Nat) (limit : Nat) (s : S) (parent : Option (Nat × L))
    (depth : Nat) (fresh : index[Hashed.of s]? = none) (room : g.states.size < limit) :
    (Graph.store index limit s parent depth g).2.1.get? (Hashed.of s) = some g.states.size := by
  simp [Graph.store, fresh, Nat.not_le_of_lt room]

private def waiting (req : Request) : Conn.Outflow where
  head := req
  events := true
  close := false
  pending := .empty
  asking := true

private def pull (req : Request) (cfg : Conn.Config) (now : Nat) (part : Http.Stream.Part) :=
  (Conn.pulled cfg now 0 0 part { slots := [.stream (waiting req)] }).slots

theorem event (req : Request) (now : Nat) :
    let e : Sse.Event := { data := "hello", id := some "1" }
    pull req {} now (.event e) = [.stream
      { waiting req with asking := false, index := 1, pending := Response.chunk e.encode, after := some "1" }] := by
  rfl

theorem poll (req : Request) (cfg : Conn.Config) (now : Nat) :
    pull req cfg now .nothing = [.stream
      { waiting req with asking := false, index := 1, again := some (now + cfg.poll_ms) }] := by
  rfl

theorem cut (req : Request) (cfg : Conn.Config) (now : Nat) :
    pull req cfg now .cut = [.stream { waiting req with asking := false, index := 1, state := .cut }] := by
  rfl

universe v
variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
  (cfg : Serving.Config S E Cmd C A L) (s : Serving.State) (id : ReqId) (req : Request)

theorem stream (status : Nat) (headers : List (String × String)) (chunks : List ByteArray) :
    let result : RouteResult S E Cmd C A L := .stream status headers chunks
    let next := (Serving.finish s id result).1
    next.running[id]? = none ∧ next.streams[id]? = some (.pulled false) := by
  simp [Serving.finish]

theorem subscription (live : cfg.live = true) (sub : Live.isSubRequest req = true) :
    (Serving.afterTop cfg s id req).1.running[id]? = some (req, "/live") := by
  simp [Serving.afterTop, live, sub]

theorem matched (ep : MountedEndpoint S E Cmd C A L) (off : cfg.live = false)
    (found : (cfg.router.route (Router.prepareRequest req)).endpoint = some ep)
    (free : ep.rateLimit = none) :
    let prepared := Router.prepareRequest req
    Serving.afterTop cfg s id req =
      Serving.run cfg.watches { s with running := s.running.insert id (prepared, ep.name) }
        id (cfg.router.route prepared).program := by
  simp [Serving.afterTop, off, found, free]

end LanesTests.Progress
