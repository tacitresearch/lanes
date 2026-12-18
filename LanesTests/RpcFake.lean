/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Proofs
import Lanes.Outside.ObjectStore

/-! # Tests of outside services played by fakes (`Rpc.Fake`)

An object store played by a fake made from its model (`Model.Rpc.Server.fake` of
`Outside.ObjectStore.server`), alone and as `Http.Loopback`'s outside: it remembers what the calls
before did, and gives no answer the model forbids, however kind the answer it was told to give. -/

namespace LanesTests.RpcFake

open Lanes Lanes.Http

abbrev Req := Outside.ObjectStore.Request String String
abbrev Ans := Outside.ObjectStore.Answer String

/-- A fake that would answer every call as kindly as it can: each put stored, each get with
`"v"`, each head present, each delete deleted. -/
def kind (_ : Outside.ObjectStore.State String String) (c : Rpc.Call Req) : Option Ans :=
  match c.request with
  | .put .. => some .stored
  | .get _ => some (.found "v")
  | .head _ => some .present
  | .delete _ => some .deleted
  | .granted .. => none

/-- The object store as a test plays it: its model, answering as kindly as the model allows. -/
def store : Rpc.Fake Req Ans (Outside.ObjectStore.State String String) :=
  Outside.ObjectStore.server.fake kind

/-- The fake's replies to `calls` in turn, numbered from zero, from its start. -/
def replies (calls : List Req) : List (Rpc.Reply Ans) :=
  (calls.foldl (fun (acc : List (Rpc.Reply Ans) × _) req =>
      let (r, d) := store.reply acc.2 ⟨acc.1.length, 1000, req⟩
      (acc.1 ++ [r], d)) ([], store.init)).1

/-- A head on a store no put reached is not answered `present`, though the fake was told to:
its model forbids it. -/
theorem head_unput_unknown : replies [.head "k"] = [.unknown] := by decide

/-- Once a put is stored, the same head is answered `present`: the fake remembers the put. -/
theorem head_after_put : replies [.put "k" "v", .head "k"] = [.answer .stored, .answer .present] := by
  decide

/-- A get is answered only with what a put sent under its key. -/
theorem get_after_put :
    replies [.put "k" "w", .get "k"] = [.answer .stored, .unknown] ∧
      replies [.put "k" "v", .get "k"] = [.answer .stored, .answer (.found "v")] := by
  decide

/-- One route that puts and one that asks whether the key holds an object. -/
def router : Router Unit String Db.NoCmd Req Ans :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "store"
    endpoints := [
      Endpoint.read "put" (.get (.seg "put")) .anon (policy := RoutePolicy.api) fun _ => do
        match ← HandlerM.call (.put "k" "v") 1000 with
        | .answer .stored => return Response.text "stored"
        | _ => return Response.text "not stored" 504,
      Endpoint.read "head" (.get (.seg "head")) .anon (policy := RoutePolicy.api) fun _ => do
        match ← HandlerM.call (.head "k") 1000 with
        | .answer .present => return Response.text "present"
        | .answer .missing => return Response.text "missing" 404
        | _ => return Response.text "not known" 504 ] }]

def status (r : Response) : Nat := r.status

def tests (_ : Unit) : List (String × Bool) :=
  let lb := Loopback.ofUnit router (Mem.held store)
  let (lb, early) := lb.send { method := .get, path := ["head"] }
  let (lb, put) := lb.send { method := .get, path := ["put"] }
  let (lb, held) := lb.send { method := .get, path := ["head"] }
  let (_, restarted) := lb.restart.send { method := .get, path := ["head"] }
  let stateless := Loopback.ofUnit router (Mem.held (Rpc.Fake.stateless fun c =>
    if c.id == 0 then .answer .stored else .answer .present))
  let (stateless, _) := stateless.send { method := .get, path := ["put"] }
  let (_, once) := stateless.send { method := .get, path := ["head"] }
  [ ("fake: a head before any put is not answered present", status early == 504),
    ("fake: a put is stored", status put == 200),
    ("fake: after the put the head is present: the fake remembers it", status held == 200),
    ("fake: a restart of the instance leaves the outside service as it was", status restarted == 200),
    ("fake: a stateless fake answers each call alone", status once == 200),
    ("fake: Loopback counts the calls it made", lb.nextCall == 3) ]

end LanesTests.RpcFake
