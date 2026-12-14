import Proofs.Domain
import Rookery.Model

/-! # Rookery as a service: `Valid` in every state `Check.Service.model` reaches of requests
through `Web.router`, and what the sign-up and log-in routes commit -/

namespace Rookery

open Lanes Lanes.Db Lanes.Check

/-- **`Valid` holds of the service.** In every state `Check.Service.model` reaches of tasks that
are requests through `Web.router`, whatever the requests and whatever salts `randomBytes` draws:
no window holds more than `maxPerWindow` posts, no account more than `maxFailures` failed
log-ins, and every post and follow names members. Every interleaving of the tasks' steps is a
run, with crashes, store calls failed or not answered that commit late or never, and moves of
the clock. -/
theorem valid_served {X R D OE : Type} [BEq X]
    (app : Service.Setup X RookeryDb RookeryError Unit Unit R D OE) (settings : Web.Settings)
    (hdb : Valid settings.config app.db)
    (htask : ∀ x, ∃ observe request draws, app.task x = route settings observe request draws)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => Valid settings.config s.db :=
  Service.invariant app hdb (fun x => by
    obtain ⟨observe, request, draws, h⟩ := htask x
    rw [h]
    exact (routes settings.config draws).task_preserves observe
      (cmd_preserves settings.config) _)
    (htaskAt := htaskAt)

/-- **`Valid` holds across `Service.ofApp` (`Rookery.valid_ofApp`).** -/
theorem valid_ofApp {R D OE : Type} (settings : Web.Settings)
    (initDb : RookeryDb) (requests : List Http.Request) (observe : Http.Response → R)
    (scenario : Service.Scenario RookeryDb := {})
    (outside : Model.Rpc.Server D (Service.AppCall (writes settings.config) Empty)
      (Service.AppReply (writes settings.config) Empty) OE := by exact Model.Rpc.Server.any _ _)
    (answers : D → Nat → List (Service.AppReply (writes settings.config) Empty) := fun _ _ => [])
    (hinit : Valid settings.config initDb) :
    (Service.model (Service.ofApp (writes settings.config) (Web.router settings) initDb requests
        observe scenario outside answers)).toSpec.Invariant
      (fun s => Valid settings.config s.db) :=
  Service.ofApp_invariant (writes settings.config) (Web.router settings) initDb requests observe
    scenario outside answers hinit
    (writes_preserves settings.config)

/-- What the check says of a password is about the hash it was given, and a hash it says to store
is the password's Argon2id encoding. -/
theorem check_stored (s : Web.Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option PasswordHash) :
    (Web.check s salt h password stored).stored = stored ∧
      ∀ hash again, Web.check s salt h password stored = .right hash (some again) →
        ∃ phc, s.password.hash salt h password = some phc ∧ again = PasswordHash.ofPhc phc := by
  unfold Web.check
  cases stored with
  | none => exact ⟨rfl, fun _ _ hright => by cases hright⟩
  | some hash =>
    dsimp only
    cases s.password.verify password ((Auth.Stored.read? hash.val).get hash.property) with
    | wrong => exact ⟨rfl, fun _ _ hright => by cases hright⟩
    | ok => exact ⟨rfl, fun _ _ hright => by cases hright⟩
    | rehash =>
      refine ⟨rfl, fun _ again hright => ?_⟩
      simp only [Checked.right.injEq, Option.map_eq_some_iff] at hright
      obtain ⟨-, phc, hh, henc⟩ := hright
      exact ⟨phc, hh, henc.symm⟩

/-- A sign-up the form lets through has the password the request's field holds, as typed. -/
private theorem signUpForm_password {minPassword : Nat} {req : Http.Request}
    {name : Name} {password : String} {kind : Kind}
    (hp : Form.run (Web.signUpForm minPassword) req = .ok (name, password, kind)) :
    req.field? "password" = some password := by
  have hsome : ((Web.signUpForm minPassword).run (Form.Data.ofRequest req)).1 =
      some (name, password, kind) := Form.runData_ok_some hp
  simp only [Web.signUpForm, Web.nameField, Web.Field.key, Form.Parser.bind_run, Form.parseRaw_run,
    Form.present_run, Form.check_run, Form.Parser.pure_run] at hsome
  cases hn : (Form.Data.ofRequest req).values.lookup "name" with
  | none => simp [hn] at hsome
  | some s =>
    by_cases he : s.isEmpty = true
    · simp [hn, he] at hsome
    · cases hpn : Except.mapError Web.NameError.message (Name.parse s) with
      | error why => simp [hn, he, hpn] at hsome
      | ok a =>
        simp only [hn, he, hpn, Bool.false_eq_true, ↓reduceIte] at hsome
        cases hf : (Form.Data.ofRequest req).values.lookup "password" with
        | none => simp [hf] at hsome
        | some p =>
          rw [← Form.Data.lookup_ofRequest, hf]
          obtain ⟨b, hb⟩ := Form.checkbox_run_fst "bot"
            (if minPassword ≤ p.length then Form.Data.ofRequest req
              else (Form.Data.ofRequest req).addError "password" (Web.passwordRule minPassword))
          simp only [hf, hb] at hsome
          simp_all

/-- **A password is hashed before it is stored.** Whatever the sign-up handler commits, as the
endpoint runs it under any error formatter, each member row it adds or changes holds the Argon2id
encoding, under the drawn salt, of the request's password field as sent. -/
theorem signUp_stores_hash {R : Type} (draws : List ByteArray)
    (cx : Web.BrowserIn Unit Unit .optional) (observe : Http.Response → R)
    (formatError : Http.Request → Nat → String → Http.Response) :
    let salt := (Service.Routes.drawNext 16 draws).1
    Service.NoCalls (fun {_} t => ∀ m ids i db r db' i', t.run m ids i db = .ok (r, db', i') →
        ∀ k row, db'.members.get k = some row → db.members.get k = some row ∨
          ∃ password phc, cx.request.field? "password" = some password ∧
            cx.env.password.hash salt.val salt.property password = some phc ∧
            row.hash = PasswordHash.ofPhc phc)
      ((routes cx.env.config draws).task observe
        (Http.HandlerM.answer (Cmd := Cmd) formatError cx.request (Web.signUp cx))) := by
  intro salt
  unfold Web.signUp
  cases hp : Form.run (Web.signUpForm cx.env.config.minPassword) cx.request with
  | error msg =>
    simp [Service.Routes.task_eq]
  | ok creds =>
    obtain ⟨name, password, kind⟩ := creds
    simp only [Http.HandlerM.answer_eq, Http.HandlerM.bindFrom_offload, Http.HandlerM.run_bind,
      Http.HandlerM.run_randomBytes, Http.HandlerM.run_compute, Db.Workflow.Of.offload_bind,
      Service.Routes.task_eq, Service.Routes.foldGo_randomBytes, routes]
    cases hh : cx.env.password.hash (Service.Routes.drawNext 16 draws).1.val
        (Service.Routes.drawNext 16 draws).1.property password with
    | none =>
      simp [hh]
    | some phc =>
      simp only [hh, Option.map_some, Http.HandlerM.run_cmd_eq,
        Http.HandlerM.bindFrom_txn, Http.HandlerM.bindFrom_offload, Http.HandlerM.bindFrom_done,
        Db.Workflow.Of.txn_bind, Db.Workflow.Of.offload_bind, Db.Workflow.Of.done_bind,
        Service.Routes.foldGo_txn,
        Service.NoCalls.txn_iff]
      refine ⟨fun m ids i db r db' i' hrun k row hget => ?_, fun o => ?_⟩
      · refine (signUp_hash cx.env.config name (PasswordHash.ofPhc phc) _ m ids i i' hrun k row hget).imp_right ?_
        exact fun hrow => ⟨password, phc, signUpForm_password hp, hh, hrow⟩
      · rcases o with reply | e | _ | _
        all_goals (try cases reply)
        all_goals (try cases e)
        all_goals simp [Web.Said.outcome,
          Web.Said.browse, Web.Said.signUp, Web.Said.error, Web.refusedEntry]

/-- **A stale check opens no session.** Whatever the log-in route commits once it has read the
stored hash, as the endpoint runs it under any error formatter, it commits on a database where
the member's hash is still the one read: the one the password was checked against. -/
theorem logInAgainst_current {R : Type} (draws : List ByteArray)
    (cx : Web.BrowserIn Unit Unit .optional) (name : Name) (password : String)
    (stored : Option PasswordHash) (observe : Http.Response → R)
    (formatError : Http.Request → Nat → String → Http.Response) :
    Service.NoCalls (fun {_} t => ∀ m ids i db r db' i', t.run m ids i db = .ok (r, db', i') →
        (db.members.get name).map (·.hash) = stored)
      ((routes cx.env.config draws).task observe
        (Http.HandlerM.answer (Cmd := Cmd) formatError cx.request
          (Web.logInAgainst cx name password stored))) := by
  let salt := (Service.Routes.drawNext 16 draws).1
  simp only [Web.logInAgainst, Http.HandlerM.answer_eq, Http.HandlerM.bindFrom_txn,
    Http.HandlerM.bindFrom_offload, Http.HandlerM.bindFrom_done,
    Http.HandlerM.run_bind, Http.HandlerM.run_randomBytes, Http.HandlerM.run_compute,
    Http.HandlerM.run_cmd_eq, Db.Workflow.Of.txn_bind, Db.Workflow.Of.offload_bind,
    Db.Workflow.Of.done_bind, Service.Routes.task_eq,
    Service.Routes.foldGo_randomBytes, Service.Routes.foldGo_compute, Service.Routes.foldGo_txn,
    routes, Service.NoCalls.txn_iff]
  refine ⟨fun m ids i db r db' i' hrun => ?_, fun o => ?_⟩
  · have hread := logIn_against cx.env.config _ name _ _ m ids i i' hrun
    exact hread.trans (check_stored cx.env salt.val salt.property password stored).1
  · rcases o with ⟨_ | _ | _⟩ | e | _ | _
    all_goals (try cases e)
    all_goals simp [Web.loggedIn, Web.Said.outcome,
      Web.Said.browse, Web.Said.logIn, Web.Said.error, Web.refusedEntry]
    all_goals split <;> simp

end Rookery
