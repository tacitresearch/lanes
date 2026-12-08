import Proofs.Domain
import Rookery.Web
import Lanes.Check

/-! Rookery as a service: `Valid` in every state `Check.Service.model` reaches of requests through `Web.router`, and what sign-up and log-in commit. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Check

/-- Rookery's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes (config : Config) (ext : ∀ {β : Type}, Web.PasswordExt β → β) :
    Service.Routes (QueryM RookeryDb RookeryError) Cmd Web.PasswordExt RookeryDb RookeryError Unit Unit where
  query q := q
  cmd c := (cmdHandler config).run c
  ext := ext

/-- A request to rookery as a task: the router's own decision. -/
def route {R : Type} (config : Config) (settings : Web.Settings)
    (ext : ∀ {β : Type}, Web.PasswordExt β → β) (observe : Http.Response → R)
    (request : Http.Request) : Program RookeryDb RookeryError Unit Unit R :=
  (routes config ext).decide (Web.router config settings) observe request

/-- **`Valid` holds of the service.** In every state `Check.Service.model` reaches of tasks that
are requests through `Web.router`, whatever the requests and however the password work answers:
no window holds more than `maxPerWindow` posts, no account more than `maxFailures` failed
log-ins, and every post and follow names members. Every interleaving of the tasks' steps is a
run, with crashes, store calls failed or not answered that commit late or never, and moves of
the clock. -/
theorem valid_service {X R D OE : Type} [BEq X]
    (app : Service.App X RookeryDb RookeryError Unit Unit R D OE) (config : Config)
    (settings : Web.Settings) (ext : ∀ {β : Type}, Web.PasswordExt β → β)
    (hdb : Valid config app.db)
    (htask : ∀ x, ∃ observe request, app.task x = route config settings ext observe request) :
    (Service.model app).toSpec.Invariant fun s => Valid config s.db :=
  Service.invariant app hdb fun x => by
    obtain ⟨observe, request, h⟩ := htask x
    rw [h]
    exact (routes config ext).task_keeps observe (cmdHandler_preserves_valid config) _

/-- What the check says of a password is about the hash it was given, and a hash it says to store
is the password's Argon2id encoding. -/
theorem check_stored (s : Web.Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option String) :
    (Web.check s salt h password stored).stored = stored ∧
      ∀ hash again, Web.check s salt h password stored = .right hash (some again) →
        ∃ phc, s.password.hash salt h password = some phc ∧ again = phc.encode := by
  unfold Web.check
  cases stored with
  | none => exact ⟨rfl, fun _ _ hright => by cases hright⟩
  | some hash =>
    simp only [bind, Option.bind]
    cases Auth.Stored.read? hash with
    | none => exact ⟨rfl, fun _ _ hright => by cases hright⟩
    | some st =>
      dsimp only
      cases s.password.verify password st with
      | wrong => exact ⟨rfl, fun _ _ hright => by cases hright⟩
      | ok => exact ⟨rfl, fun _ _ hright => by cases hright⟩
      | rehash =>
        refine ⟨rfl, fun _ again hright => ?_⟩
        simp only [Checked.right.injEq, Option.map_eq_some_iff] at hright
        obtain ⟨-, phc, hh, henc⟩ := hright
        exact ⟨phc, hh, henc.symm⟩

/-- **A password is hashed before it is stored.** Whatever the sign-up handler commits, each member
row it adds or changes holds the Argon2id encoding of the request's password. -/
theorem signUp_stores_hash {R : Type} (config : Config) (s : Web.Settings) (salt : ByteArray)
    (h : salt.size = 16) (ctx : Http.Effect.Ctx Web.BrowserUser Web.AppEnv) (observe : Http.Response → R) :
    Service.Front (fun {_} t => ∀ m ids i db r db' i', t.run m ids i db = .ok (r, db', i') →
        ∀ k row, db'.members.get k = some row → db.members.get k = some row ∨
          ∃ password phc, ctx.request.field? "password" = some password ∧
            s.password.hash salt h password = some phc ∧ row.hash = phc.encode)
      ((routes config (Web.runPasswordExt s salt h)).task observe ((Web.signUp ctx).map .response)) := by
  unfold Web.signUp
  dsimp only
  cases hp : ctx.request.parseForm (Web.credentialsForm ctx.env.settings.minPassword) with
  | error msg => simp only [Db.Program.Of.map, Service.Routes.task, Db.Program.Of.bind, Db.Program.Of.fold, Service.Routes.answer, Http.Effect.RouteResult.answer, Service.Front]
  | ok creds =>
    obtain ⟨name, password⟩ := creds
    have hfield : ctx.request.field? "password" = some password := by
      simp only [Http.Request.parseForm, Web.credentialsForm, Bind.bind, Pure.pure,
        Http.FormSpec.parseWith, Http.FormSpec.req, Http.FormSpec.fail] at hp
      cases hn : (ctx.request.form.find? (·.1 == "name")).bind (fun x => Name.ofString? x.2) with
      | none => simp [hn] at hp
      | some n =>
        simp only [hn] at hp
        cases hf : ctx.request.form.find? (·.1 == "password") with
        | none => simp [hf] at hp
        | some p =>
          simp only [hf] at hp
          split at hp
          · simp at hp
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
            simp [Http.Request.field?, hf, hp.2]
    cases hh : s.password.hash salt h password with
    | none => simp only [Db.Program.Of.map, Service.Routes.task, Db.Program.Of.bind, Db.Program.Of.fold, Service.Routes.answer, Http.Effect.RouteResult.answer, routes, Web.runPasswordExt, hh, Option.map_none, Service.Front]
    | some phc =>
      simp only [Http.Effect.RouteProgram.withTxn, Db.Program.Of.map, Service.Routes.task, Db.Program.Of.bind, Db.Program.Of.fold, Service.Routes.answer, Http.Effect.RouteResult.answer, routes, Web.runPasswordExt, hh, Option.map_some, Service.Front]
      refine ⟨fun m ids i db r db' i' hrun k row hget => ?_, fun o => by cases o <;> trivial⟩
      refine (signUp_hash config name.val phc.encode _ m ids i i' hrun k row hget).imp_right ?_
      exact fun hrow => ⟨password, phc, hfield, hh, hrow⟩

/-- **A stale check opens no session.** Whatever the log-in route commits once it has read the
stored hash, it commits on a database where the member's hash is still the one read: the one
the password was checked against. -/
theorem logInAgainst_current {R : Type} (config : Config) (s : Web.Settings) (salt : ByteArray)
    (h : salt.size = 16) (ctx : Http.Effect.Ctx Web.BrowserUser Web.AppEnv) (name : Name) (password : String)
    (stored : Option String) (observe : Http.Response → R) :
    Service.Front (fun {_} t => ∀ m ids i db r db' i', t.run m ids i db = .ok (r, db', i') →
        (db.members.get name.val).map (·.hash) = stored)
      ((routes config (Web.runPasswordExt s salt h)).task observe
        ((Web.logInAgainst ctx name password stored).map .response)) := by
  refine ⟨fun m ids i db r db' i' hrun => ?_, fun o => by cases o <;> trivial⟩
  have hread := logIn_against config _ name.val _ m ids i i' hrun
  exact hread.trans (check_stored s salt h password stored).1

end Rookery
