import Proofs.Domain
import Rookery.Web
import Lanes.Check

/-! Rookery as a service: `Valid` in every state `Check.Service.model` reaches of requests through `Web.router`, and what sign-up and log-in commit. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Check

/-- Rookery's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes (config : Config) (draws : List ByteArray := []) :
    Service.Routes RookeryDb RookeryError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c
  draws := draws

/-- A request to rookery as a task: the router's own decision. -/
def route {R : Type} (config : Config) (settings : Web.Settings)
    (observe : Http.Response → R) (request : Http.Request) (draws : List ByteArray := []) :
    Workflow RookeryDb RookeryError Unit Unit R :=
  (routes config draws).decide (Web.router config settings) observe request

/-- **`Valid` holds of the service.** In every state `Check.Service.model` reaches of tasks that
are requests through `Web.router`, whatever the requests and whatever salts `randomBytes` draws:
no window holds more than `maxPerWindow` posts, no account more than `maxFailures` failed
log-ins, and every post and follow names members. Every interleaving of the tasks' steps is a
run, with crashes, store calls failed or not answered that commit late or never, and moves of
the clock. -/
theorem valid_service {X R D OE : Type} [BEq X]
    (app : Service.Setup X RookeryDb RookeryError Unit Unit R D OE) (config : Config)
    (settings : Web.Settings)
    (hdb : Valid config app.db)
    (htask : ∀ x, ∃ observe request draws, app.task x = route config settings observe request draws)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => Valid config s.db :=
  Service.invariant app hdb (fun x => by
    obtain ⟨observe, request, draws, h⟩ := htask x
    rw [h]
    exact (routes config draws).task_preserves observe (cmdHandler_preserves_valid config) _)
    (htaskAt := htaskAt)

/-- **`Valid` holds across `Service.ofApp` (`Rookery.valid_ofApp`).** -/
theorem valid_ofApp {R D OE : Type} (config : Config) (settings : Web.Settings)
    (initDb : RookeryDb) (requests : List Http.Request) (observe : Http.Response → R)
    (scenario : Service.Scenario RookeryDb := {})
    (outside : Model.Rpc.Server D (Service.AppCall (spec config) Empty)
      (Service.AppReply (spec config) Empty) OE := by exact Model.Rpc.Server.any _ _)
    (answers : D → Nat → List (Service.AppReply (spec config) Empty) := fun _ _ => [])
    (hinit : Valid config initDb) :
    (Service.model (Service.ofApp (spec config) (Web.router config settings) initDb requests
        observe scenario outside answers)).toSpec.Invariant
      (fun s => Valid config s.db) :=
  Service.ofApp_invariant (spec config) (Web.router config settings) initDb requests observe
    scenario outside answers hinit
    (.of_commands rfl rfl (cmdHandler_preserves_valid config))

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

private theorem credentialsForm_password {minPassword : Nat} {req : Http.Request}
    {name : Name} {password : String}
    (hp : Form.runFirst (Web.credentialsForm minPassword) req = .ok (name, password)) :
    req.field? "password" = some password := by
  have hrun : Form.run (Web.credentialsForm minPassword) req = .ok (name, password) := by
    unfold Form.runFirst at hp
    cases h : Form.run (Web.credentialsForm minPassword) req with
    | error _ => rw [h] at hp; cases hp
    | ok _ => rw [h] at hp; cases hp; rfl
  have hsome : ((Web.credentialsForm minPassword).run (Form.Data.ofRequest req)).1 =
      some (name, password) := Form.runData_ok_some hrun
  dsimp [Web.credentialsForm, Form.parseOption, Form.present, Form.failOn, Bind.bind, Pure.pure] at hsome
  cases hn : ((Form.Data.ofRequest req).values.lookup "name").bind Name.ofString? with
  | none => simp [hn] at hsome
  | some n =>
    simp only [hn] at hsome
    cases hf : (Form.Data.ofRequest req).values.lookup "password" with
    | none => simp [hf] at hsome
    | some s =>
      simp only [hf] at hsome
      split at hsome
      · simp at hsome
      · dsimp at hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rw [← Form.Data.lookup_ofRequest, hf, hsome.2]

/-- **A password is hashed before it is stored.** Whatever the sign-up handler commits, as the
endpoint runs it under any error formatter, each member row it adds or changes holds the Argon2id
encoding of the request's password under the drawn salt. -/
theorem signUp_stores_hash {R : Type} (config : Config) (draws : List ByteArray)
    (ctx : Http.Ctx Web.AppEnv) (csrf : Option String) (observe : Http.Response → R)
    (formatError : Http.Request → Nat → String → Http.Response) :
    let salt := (Service.Routes.drawNext 16 draws).1
    Service.NoCalls (fun {_} t => ∀ m ids i db r db' i', t.run m ids i db = .ok (r, db', i') →
        ∀ k row, db'.members.get k = some row → db.members.get k = some row ∨
          ∃ password phc, ctx.request.field? "password" = some password ∧
            ctx.env.settings.password.hash salt.val salt.property password = some phc ∧
            row.hash = phc.encode)
      ((routes config draws).task observe
        (Http.HandlerM.answer (Cmd := Cmd) formatError ctx.request (Web.signUp ctx csrf))) := by
  intro salt
  unfold Web.signUp
  cases hp : Form.runFirst (Web.credentialsForm ctx.env.settings.minPassword) ctx.request with
  | error msg =>
    simp only [Http.HandlerM.answer_pure, Http.RouteEnd.toResult_response, Service.Routes.task, Service.Routes.foldGo,
      Db.Workflow.Of.fold, Service.Routes.finishResult, Service.NoCalls]
  | ok creds =>
    obtain ⟨name, password⟩ := creds
    have hfield : ctx.request.field? "password" = some password := credentialsForm_password hp
    simp only [Http.HandlerM.answer_eq, Http.HandlerM.run_bind, Http.HandlerM.run_randomBytes,
      Http.HandlerM.run_compute, Http.RouteEnd.toResult_response, Db.Workflow.Of.bind,
      Db.Workflow.Of.map, Service.Routes.task, Service.Routes.foldGo, Db.Workflow.Of.fold, routes]
    cases hh : ctx.env.settings.password.hash (Service.Routes.drawNext 16 draws).1.val
        (Service.Routes.drawNext 16 draws).1.property password with
    | none =>
      simp only [Option.map_none, Http.HandlerM.run_pure, Db.Workflow.Of.map, Db.Workflow.Of.fold,
        Service.Routes.finishResult, Service.NoCalls]
    | some phc =>
      simp only [Option.map_some, Http.HandlerM.run_bind, Http.HandlerM.run_cmd_eq,
        Db.Workflow.Of.bind, Db.Workflow.Of.map, Db.Workflow.Of.fold, Service.NoCalls]
      refine ⟨fun m ids i db r db' i' hrun k row hget => ?_, fun o => by cases o <;> trivial⟩
      refine (signUp_hash config name.val phc.encode _ m ids i i' hrun k row hget).imp_right ?_
      exact fun hrow => ⟨password, phc, hfield, hh, hrow⟩

/-- **A stale check opens no session.** Whatever the log-in route commits once it has read the
stored hash, as the endpoint runs it under any error formatter, it commits on a database where
the member's hash is still the one read: the one the password was checked against. -/
theorem logInAgainst_current {R : Type} (config : Config) (draws : List ByteArray)
    (ctx : Http.Ctx Web.AppEnv) (csrf : Option String) (name : Name) (password : String)
    (stored : Option String) (observe : Http.Response → R)
    (formatError : Http.Request → Nat → String → Http.Response) :
    Service.NoCalls (fun {_} t => ∀ m ids i db r db' i', t.run m ids i db = .ok (r, db', i') →
        (db.members.get name.val).map (·.hash) = stored)
      ((routes config draws).task observe
        (Http.HandlerM.answer (Cmd := Cmd) formatError ctx.request
          (Web.logInAgainst ctx csrf name password stored))) := by
  let salt := (Service.Routes.drawNext 16 draws).1
  simp only [Web.logInAgainst, Http.HandlerM.answer_eq, Http.HandlerM.run_bind,
    Http.HandlerM.run_randomBytes, Http.HandlerM.run_compute, Http.HandlerM.run_cmd_eq,
    Http.RouteEnd.toResult_response, Db.Workflow.Of.bind, Db.Workflow.Of.map, Service.Routes.task, Service.Routes.foldGo,
    Db.Workflow.Of.fold, routes, Service.NoCalls]
  refine ⟨fun m ids i db r db' i' hrun => ?_, fun o => by cases o <;> trivial⟩
  have hread := logIn_against config _ name.val _ m ids i i' hrun
  exact hread.trans (check_stored ctx.env.settings salt.val salt.property password stored).1

end Rookery
