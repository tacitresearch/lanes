import Rookery.Web

/-!
# Serving rookery

Serves `Web.router` directly on the multi-core event loops (`Http.App.router`). Only `POST /signup`
and `POST /login` run through per-route `EdgeRoute`s in the offload pool (for Argon2id password
hashing/verification and reading the stored hash); every other route runs directly on the core
loops with zero offload overhead and zero fake headers. This file only performs (rule 3.9).
-/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  server : ServerConfig

def storedHash (n : String) : Query (Option String) := do
  return (← members.key.queryGet n).map (·.hash)

def hashOf : Handler String (Option String) where
  txn n := (storedHash n).txn

def hashes : Program String (Option String) :=
  { schema := [members.table], handler := hashOf, queries := fun n => some ⟨storedHash n, fun _ => rfl⟩ }

private def authEdgePolicy (s : Web.Settings) : RoutePolicy :=
  { auth := .any, csrf := true, maxBodyBytes := some s.maxBody_bytes }

private def signUpEdge (s : Web.Settings) : EdgeRoute Web.Identity Ask Response :=
  EdgeRoute.txn Web.Routes.signUp
    (fun () ctx => do
      let salt ← Lanes.randomBytes 16
      if h : salt.size = 16 then
        return Web.hashSignUp s salt h ctx.request (ctx.auth.map (·.csrfToken))
      else
        return .error (Http.Response.text "random bytes unavailable\n" 500))
    (fun () ctx req =>
      .ok (Web.askAt ctx req, fun r => Web.encodeHtml s r.name r.reply))
    (authEdgePolicy s)

private def logInEdge (s : Web.Settings) (read : Calls hashes) :
    EdgeRoute Web.Identity Ask Response :=
  EdgeRoute.txn Web.Routes.logIn
    (fun () ctx => do
      let (name, password) ← match Web.parseCredentials s ctx.request (ctx.auth.map (·.csrfToken)) with
        | .ok creds => pure creds
        | .error resp => return .error resp
      let salt ← Lanes.randomBytes 16
      let stored ← (read.call name.val).block
      if h : salt.size = 16 then
        return Web.checkLogInCredentials s salt h name password stored
      else
        return .error (Http.Response.text "random bytes unavailable\n" 500))
    (fun () ctx req =>
      .ok (Web.askAt ctx req, fun r => Web.encodeHtml s r.name r.reply))
    (authEdgePolicy s)

/-- Serve on `store`; or the problems that stop it, which the store gives: on PostgreSQL a
database that cannot be reached, a migration that fails, tables other than the declared ones, or
a sequence of ids other than the one declared. -/
def start {S : Type} [WebStore S] (store : S) (d : Deployment) : Async (Except (List String) Running) := do
  let hashCalls ← match ← Db.Store.start store hashes with
    | .ok calls => pure calls
    | .error problems => return .error problems
  match ← Http.start store (program d.config) with
  | .error problems => return .error problems
  | .ok started =>
    let keys := d.settings.keys.current :: d.settings.keys.previous
    let edges := [signUpEdge d.settings, logInEdge d.settings hashCalls]
    return .ok (← serve (.router started (Web.router d.settings) edges { live := { keys } }) d.server)

end Rookery.Serve
