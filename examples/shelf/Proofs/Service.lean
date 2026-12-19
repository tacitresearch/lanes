import Lanes.Proofs
import Shelf.Model
import Proofs.Domain

/-!
The shelf composed with `Outside.ObjectStore.server`: every upload recorded with a size was
answered `present` by a `head`, so a `put` (or a browser's `granted` upload) was sent under its
key (`Outside.ObjectStore.HeldSent`). Nothing executable imports this file.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Http Lanes.Check Lanes.Outside

/-! ## Database invariant: keyed uploads, each stored upload in `held` -/

/-- Every upload in `db.uploads` is stored under its own `(owner, id)` key. -/
def UploadsKeyed (db : ShelfDb) : Prop :=
  ∀ k u, db.uploads.get k = some u → (u.owner, u.id) = k

/-- Every upload is keyed, and every upload recorded with a size has its object key in `held`. -/
def DbHeld (held : List S3.Key) (db : ShelfDb) : Prop :=
  UploadsKeyed db ∧
    ∀ k u, db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
      Web.objectKey u.id ∈ held

private theorem dbHeld_empty (held : List S3.Key) : DbHeld held ShelfDb.empty := by
  refine ⟨fun k _ h => ?_, fun k _ h => ?_⟩
  · rw [show ShelfDb.empty.uploads.get k = none from TableMap.get_empty k] at h; cases h
  · rw [show ShelfDb.empty.uploads.get k = none from TableMap.get_empty k] at h; cases h

private theorem dbHeld_mono {held held' : List S3.Key} (hsub : ∀ k ∈ held, k ∈ held')
    {db : ShelfDb} (h : DbHeld held db) : DbHeld held' db :=
  ⟨h.1, fun k u hget bytes hst => hsub _ (h.2 k u hget bytes hst)⟩

/-- Whether `cmd` is allowed given the keys `held` already answered `present` by a `head`:
only `seen _ file (.stored _)` requires `Web.objectKey file ∈ held`. -/
def ShelfCmd.AllowedWith {β : Type} (held : List S3.Key) : ShelfCmd β → Prop
  | .seen _ file (.stored _) => Web.objectKey file ∈ held
  | _ => True

private theorem cmd_preserves_dbHeld (config : Config) {held : List S3.Key} {β : Type}
    (cmd : ShelfCmd β) (hallow : cmd.AllowedWith held) :
    ((cmdHandler config).run cmd).Preserves (DbHeld held) := by
  intro m db ⟨hkeyed, hheld⟩
  cases cmd
  case begin who =>
    unfold cmdHandler begin count pendingCount
    db_wp
    refine ⟨fun _ => ⟨hkeyed, hheld⟩, fun _ => ⟨fun _ => ⟨hkeyed, hheld⟩, fun _ id _ => ⟨?_, ?_⟩⟩⟩
    · intro k u hget
      rw [TableMap.get_upsert] at hget
      split at hget
      · next hk => cases hget; exact (beq_iff_eq.mp hk).symm
      · exact hkeyed k u hget
    · intro k u hget bytes hst
      rw [TableMap.get_upsert] at hget
      split at hget
      · cases hget; cases hst
      · exact hheld k u hget bytes hst
  case seen who file head =>
    cases head with
    | missing => unfold cmdHandler seen; db_wp; exact ⟨hkeyed, hheld⟩
    | stored bytes =>
      have hmem : Web.objectKey file ∈ held := hallow
      unfold cmdHandler seen
      db_wp
      cases hv : db.uploads.get (who, file) with
      | none => db_wp; exact ⟨hkeyed, hheld⟩
      | some v =>
        dsimp only
        cases hst : v.state with
        | stored _ => db_wp; exact ⟨hkeyed, hheld⟩
        | pending =>
          dsimp only
          db_wp
          refine ⟨fun hkey => ?_, fun _ => ⟨hkeyed, hheld⟩⟩
          obtain ⟨hko, hki⟩ := (Bool.and_eq_true _ _).mp hkey
          have hko : v.owner = who := beq_iff_eq.mp hko
          have hki : v.id = file := beq_iff_eq.mp hki
          refine ⟨?_, ?_⟩
          · intro k u hget
            rw [TableMap.get_upsert] at hget
            split at hget
            · next hk => cases hget; exact (beq_iff_eq.mp hk).symm
            · exact hkeyed k u hget
          · intro k u hget b hst'
            rw [TableMap.get_upsert] at hget
            split at hget
            · cases hget; simpa [hki] using hmem
            · exact hheld k u hget b hst'
  case delete who file =>
    unfold cmdHandler delete
    db_wp
    have hstep : DbHeld held { db with uploads := (db.uploads.deleteReturning (who, file)).2 } := by
      refine ⟨?_, ?_⟩
      · intro k u hget
        exact hkeyed k u (TableMap.get_deleteReturning_mem hget)
      · intro k u hget bytes hst
        exact hheld k u (TableMap.get_deleteReturning_mem hget) bytes hst
    simp only [TableMap.get_deleteReturning_fst]
    cases db.uploads.get (who, file) with
    | none => dsimp only; db_wp; exact hstep
    | some u =>
      dsimp only
      db_wp
      refine ShelfDb.deletesQueue.wp_enqueueWithId _ _ _ m _ ?_ ?_
      · dsimp only; intro _ _; exact hstep
      · intro _ _; exact hstep
  case claimOAuthState state expires_ms =>
    unfold cmdHandler
    db_wp
    exact ⟨hkeyed, hheld⟩
  case openSession who at_s =>
    unfold cmdHandler openSession
    db_wp
    intro id; split
    · exact ⟨hkeyed, hheld⟩
    · trivial
  case closeSession sid =>
    unfold cmdHandler closeSession
    db_wp
    exact ⟨hkeyed, hheld⟩

private theorem prunePending_preserves_dbHeld (held : List S3.Key) (cutoff_ms : Int64) :
    (prunePending cutoff_ms).Preserves (DbHeld held) := by
  intro m db ⟨hkeyed, hheld⟩
  unfold prunePending
  db_wp
  refine ⟨?_, ?_⟩
  · intro k u hget
    have hmem := (TableMap.get_some_iff_mem _ _ _).mp hget
    rw [TableMap.entries_deleteWhere, List.mem_filter] at hmem
    exact hkeyed k u ((TableMap.get_some_iff_mem _ _ _).mpr hmem.1)
  · intro k u hget bytes hst
    have hmem := (TableMap.get_some_iff_mem _ _ _).mp hget
    rw [TableMap.entries_deleteWhere, List.mem_filter] at hmem
    exact hheld k u ((TableMap.get_some_iff_mem _ _ _).mpr hmem.1) bytes hst

private theorem pruneSessions_preserves_dbHeld (held : List S3.Key) (cutoff_ms : Int64) :
    (Auth.Rows.Sessions.pruneBefore (E := ShelfError) ShelfDb.sessionsRef (cutoff_ms / 1000)).Preserves
      (DbHeld held) :=
  DbM.preserves_of_writesOnly_one
    (Auth.Rows.Sessions.pruneBefore_writesOnly ShelfDb.sessionsRef (cutoff_ms / 1000))
    (fun _ _ h => h)

/-! ## Workflow and route discipline -/

/-- A workflow only commits a transaction that preserves `DbHeld held'` for every superset `held'`
of `held`, advancing `held` only when a `head key` call is answered `.head (.stored _)`. -/
def StoredHeld {R : Type} (held : List S3.Key) :
    Workflow ShelfDb ShelfError StoreCall StoreAnswer R → Prop
  | .done _ => True
  | .query _ k => ∀ o, StoredHeld held (k o)
  | .watch _ k => ∀ o, StoredHeld held (k o)
  | .txn c k =>
      (∀ held', (∀ x ∈ held, x ∈ held') → c.Preserves (DbHeld held')) ∧
      ∀ o, StoredHeld held (k o)
  | .call req _ k =>
      ∀ reply : Model.Rpc.Reply StoreAnswer,
        match req, reply with
        | some (.head key), .answer (.head (.stored _)) =>
            StoredHeld (ObjectStore.insertNew key held) (k reply)
        | _, _ => StoredHeld held (k reply)

private theorem StoredHeld.mono {R : Type} {held held' : List S3.Key}
    (hsub : ∀ x ∈ held, x ∈ held') :
    ∀ {w : Workflow ShelfDb ShelfError StoreCall StoreAnswer R},
      StoredHeld held w → StoredHeld held' w
  | .done _, _ => trivial
  | .query _ _, h => fun o => StoredHeld.mono hsub (h o)
  | .watch _ _, h => fun o => StoredHeld.mono hsub (h o)
  | .txn _ _, ⟨hc, hk⟩ =>
      ⟨fun h'' hsub' => hc h'' (fun x hx => hsub' x (hsub x hx)),
       fun o => StoredHeld.mono hsub (hk o)⟩
  | .call req _ _, h => fun reply => by
      have hr := h reply
      cases req with
      | none => exact StoredHeld.mono hsub hr
      | some q =>
        cases q <;> cases reply with
        | unknown => exact StoredHeld.mono hsub hr
        | answer a =>
          cases a with
          | head hd =>
            cases hd with
            | stored _ =>
              first
                | exact StoredHeld.mono (fun x hx => by
                    rw [ObjectStore.mem_insertNew] at hx ⊢
                    exact hx.imp id (hsub x)) hr
                | exact StoredHeld.mono hsub hr
            | missing => exact StoredHeld.mono hsub hr
          | _ => exact StoredHeld.mono hsub hr
  | .offload op _, _ => nomatch op

private abbrev ShelfRouteM :=
  RouteM.Of ShelfDb ShelfError ShelfCmd Web.ShelfCall Web.ShelfReply Mem.None
    (RouteResult ShelfDb ShelfError ShelfCmd Web.ShelfCall Web.ShelfReply)

/-- Route-level counterpart of `StoredHeld`: every `ShelfCmd.seen _ file (.stored _)` is preceded
by a `ShelfCall.head file` answered `.head (.stored _)`, and the route returns a plain response or
chunked stream (not a pull stream or WebSocket). -/
private def RouteStoredHeld (held : List S3.Key) : ShelfRouteM → Prop
  | .done (.response _) => True
  | .done (.stream ..) => True
  | .done (.streamPull ..) => False
  | .done (.ws ..) => False
  | .query _ k => ∀ o, RouteStoredHeld held (k o)
  | .watch _ k => ∀ o, RouteStoredHeld held (k o)
  | .txn c k => c.AllowedWith held ∧ ∀ o, RouteStoredHeld held (k o)
  | .call req _ k =>
      ∀ reply : Model.Rpc.Reply Web.ShelfReply,
        match req, reply with
        | .head file, .answer (.head (.stored _)) =>
            RouteStoredHeld (ObjectStore.insertNew (Web.objectKey file) held) (k reply)
        | _, _ => RouteStoredHeld held (k reply)
  | .offload (.liveToken ..) k => ∀ tok, RouteStoredHeld held (k tok)
  | .offload (.randomBytes _) k => ∀ b, RouteStoredHeld held (k b)
  | .offload (.compute f) k => RouteStoredHeld held (k (f ()))

private theorem RouteStoredHeld.mapResponse {held : List S3.Key} (f : Response → Response)
    {p : ShelfRouteM} (h : RouteStoredHeld held p) : RouteStoredHeld held (p.mapResponse f) := by
  induction p generalizing held with
  | done res => cases res <;> exact h
  | query _ _ ih => exact fun o => ih o (h o)
  | watch _ _ ih => exact fun o => ih o (h o)
  | txn _ _ ih => exact ⟨h.1, fun o => ih o (h.2 o)⟩
  | call req _ _ ih =>
    intro reply
    have hr := h reply
    cases req <;> cases reply with
    | unknown => exact ih .unknown hr
    | answer a =>
      cases a with
      | head hd => cases hd <;> exact ih _ hr
      | oauth _ => exact ih _ hr
  | offload op _ ih =>
    cases op with
    | liveToken _ _ _ => exact fun tok => ih tok (h tok)
    | randomBytes _ => exact fun b => ih b (h b)
    | compute _ => exact ih _ h
    | mem op => exact nomatch op

private theorem RouteStoredHeld.toWorkflow {R : Type} (config : Config) (observe : Response → R) :
    ∀ {held : List S3.Key} (p : ShelfRouteM) (ds : List ByteArray),
      RouteStoredHeld held p →
      StoredHeld held ((routes config).foldGo (fun res _ => (routes config).finishResult observe res) p ds)
  | _, .done (.response _), _, _ => trivial
  | _, .done (.stream ..), _, _ => trivial
  | _, .done (.streamPull ..), _, h => False.elim h
  | _, .done (.ws ..), _, h => False.elim h
  | _, .query _ k, ds, h => fun o => RouteStoredHeld.toWorkflow config observe (k o) ds (h o)
  | _, .watch _ k, ds, h => fun o => RouteStoredHeld.toWorkflow config observe (k o) ds (h o)
  | held, .txn c k, ds, ⟨hc, hk⟩ =>
      ⟨fun held' hsub => cmd_preserves_dbHeld config c (by
          cases c with
          | seen _ file hd => cases hd with
            | stored _ => exact hsub _ hc
            | missing => trivial
          | _ => trivial),
       fun o => RouteStoredHeld.toWorkflow config observe (k o) ds (hk o)⟩
  | held, .call req _ k, ds, h => fun reply => by
      cases req with
      | head file =>
        cases reply with
        | unknown => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
        | answer a =>
          cases a with
          | head hd =>
            cases hd with
            | stored bytes =>
              exact RouteStoredHeld.toWorkflow config observe (k (.answer (.head (.stored bytes)))) ds
                (h (.answer (.head (.stored bytes))))
            | missing =>
              exact RouteStoredHeld.toWorkflow config observe (k (.answer (.head .missing))) ds
                (h (.answer (.head .missing)))
          | stored => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
          | deleted => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
          | refused => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
      | oauth c =>
        cases reply with
        | unknown => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
        | answer a =>
          cases a with
          | head hd => exact RouteStoredHeld.toWorkflow config observe (k (.answer (.head hd))) ds (h (.answer (.head hd)))
          | stored => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
          | deleted => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
          | refused => exact RouteStoredHeld.toWorkflow config observe (k .unknown) ds (h .unknown)
  | _, .offload (.liveToken _ _ _) k, ds, h => RouteStoredHeld.toWorkflow config observe (k _) ds (h _)
  | _, .offload (.randomBytes n) k, ds, h =>
      RouteStoredHeld.toWorkflow config observe (k (Service.Routes.drawNext n ds).1)
        (Service.Routes.drawNext n ds).2 (h (Service.Routes.drawNext n ds).1)
  | _, .offload (.compute f) k, ds, h => RouteStoredHeld.toWorkflow config observe (k (f ())) ds h

private theorem RouteStoredHeld.of_read {held : List S3.Key}
    (fmt : Request → Nat → String → Response) (req : Request)
    (m : ReadHandlerM.Of ShelfDb ShelfError Web.ShelfCall Web.ShelfReply Mem.None Response) :
    RouteStoredHeld held
      ((HandlerM.answer (Cmd := ShelfCmd) fmt req m).mapCmd (fun c => nomatch c)) := by
  rw [HandlerM.answer_eq]
  suffices ∀ (e : Effects) (held : List S3.Key)
      (p : RouteM.Of ShelfDb ShelfError NoCmd Web.ShelfCall Web.ShelfReply Mem.None
        (Except StoreFault Response)),
      RouteStoredHeld held
        ((HandlerM.bindFrom e p fun e' r => .done (HandlerM.answered fmt req e' r)).mapCmd
          (fun c => nomatch c)) from
    this .clean held (HandlerM.run m)
  intro e held p
  induction p generalizing e held with
  | done a => cases a <;> trivial
  | query _ _ ih => exact fun o => ih o e held
  | watch _ _ ih => exact fun o => ih o e held
  | txn c _ => exact nomatch c
  | call req' _ _ ih =>
    intro reply
    cases req' <;> cases reply with
    | unknown => exact ih .unknown _ held
    | answer a =>
      cases a with
      | head hd => cases hd <;> exact ih _ _ _
      | oauth _ => exact ih _ _ held
  | offload op _ ih =>
    cases op with
    | liveToken _ _ _ => exact fun tok => ih tok e held
    | randomBytes _ => exact fun b => ih b e held
    | compute _ => exact ih _ e held
    | mem op => exact nomatch op

/-- Every endpoint of `shelfSub` satisfies `RouteStoredHeld []`. -/
private theorem shelfSub_storedHeld (config : Config) (s : Web.Settings) :
    ∀ e ∈ (Web.shelfSub config s).endpoints, ∀ (r : Request) fn ctx auth,
      e.match? r = some fn →
      RouteStoredHeld [] (fn (Web.shelfSub config s).formatError ctx auth) := by
  simp only [Web.shelfSub, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  and_intros <;> intro r fn ctx auth hm
  · -- home (read)
    exact Endpoint.read_holds _ _ _ _ _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth
      fun _ _ _ _ => RouteStoredHeld.of_read _ _ _
  · -- upload (read)
    exact Endpoint.read_holds _ _ _ _ _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth
      fun _ _ _ _ => RouteStoredHeld.of_read _ _ _
  · -- begin (write)
    exact Endpoint.write_holds _ _ _ _ _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth
      fun _ _ _ _ => by
        dsimp only
        simp only [HandlerM.answer_eq_answerAfter, HandlerM.bind_eq_andThen,
          HandlerM.answerAfter_andThen_cmd, HandlerM.answerAfter_pure]
        exact ⟨trivial, fun o => by cases o <;> trivial⟩
  · -- uploaded (write): the one route that issues `ShelfCmd.seen`
    exact Endpoint.write_holds _ _ _ _ _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth
      fun file _ cap _ => by
        dsimp only
        simp only [HandlerM.answer_eq_answerAfter, HandlerM.bind_eq_andThen,
          HandlerM.answerAfter_andThen_total]
        intro o
        cases o with
        | ok res =>
          cases res with
          | none =>
            simp only [HandlerM.answerAfter_pure]
            trivial
          | some u =>
            obtain ⟨_, _, st, _⟩ := u
            cases st with
            | stored _ =>
              simp only [HandlerM.answerAfter_pure]
              trivial
            | pending =>
              simp only [HandlerM.answerAfter_andThen_call]
              intro reply
              cases reply with
              | unknown =>
                simp only [HandlerM.answerAfter_fail]
                trivial
              | answer a' =>
                cases a' with
                | oauth _ =>
                  simp only [HandlerM.answerAfter_fail]
                  trivial
                | head hd =>
                  simp only [HandlerM.answerAfter_andThen_cmd, HandlerM.answerAfter_pure]
                  cases hd with
                  | missing => exact ⟨trivial, fun o => by cases o <;> trivial⟩
                  | stored bytes =>
                    exact ⟨ObjectStore.mem_insertNew.mpr (.inl rfl), fun o => by cases o <;> trivial⟩
        | aborted _ => trivial
        | failed _ => trivial
        | unknown _ => trivial
  · -- delete (write)
    exact Endpoint.write_holds _ _ _ _ _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth
      fun _ _ _ _ => by
        dsimp only
        simp only [HandlerM.answer_eq_answerAfter, HandlerM.bind_eq_andThen,
          HandlerM.answerAfter_andThen_cmd, HandlerM.answerAfter_pure]
        exact ⟨trivial, fun o => by cases o <;> trivial⟩
  · -- signOut (write)
    exact Endpoint.write_holds _ _ _ _ _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth
      fun _ _ _ _ => by
        dsimp only [Web.signOut]
        simp only [HandlerM.answer_eq_answerAfter, HandlerM.bind_eq_andThen,
          HandlerM.answerAfter_andThen_cmd, HandlerM.answerAfter_pure]
        exact ⟨trivial, fun o => by cases o <;> trivial⟩
  · -- assets (static)
    exact Endpoint.static_holds _ _ (RouteStoredHeld []) (fun _ => trivial) hm _ ctx auth

/-- Any `OAuth.subRouter` endpoint mapped into `ShelfCall`/`ShelfReply` only issues
`claimOAuthState` and `openSession` and returns `.response`, so it satisfies `RouteStoredHeld []`. -/
private theorem signInSub_storedHeld (config : Config) (s : Web.Settings)
    (signIn : OAuth.SignIn.Config) :
    ∀ e ∈ (Web.signInSub config s signIn).endpoints, ∀ (r : Request) fn ctx auth,
      e.match? r = some fn →
      RouteStoredHeld [] (fn (Web.signInSub config s signIn).formatError ctx auth) := by
  intro e he r fn ctx auth hm
  simp only [Web.signInSub, SubRouter.mapCall_endpoints, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  simp only [Endpoint.mapCall_match?, Option.map_eq_some_iff] at hm
  obtain ⟨fn₀, hm₀, rfl⟩ := hm
  let fromRep : Model.Rpc.Reply Web.ShelfReply → Model.Rpc.Reply OAuth.CallReply :=
    fun | .answer (.oauth r) => .answer r | .answer (.head _) | .unknown => .unknown
  refine OAuth.subRouter_holds _ _ _ _ _ _ _ _ _ (fun c => ShelfCmd.AllowedWith [] c)
    (fun _ _ => ?_) (fun _ who _ => ?_)
    (fun p => RouteStoredHeld [] ((p.mapCall Web.ShelfCall.oauth fromRep).map
      (RouteResult.mapCall Web.ShelfCall.oauth fromRep)))
    (fun _ => trivial)
    (fun _ _ h => h)
    (fun _ _ h => h)
    (fun _ _ hc hk => ⟨hc, hk⟩)
    (fun _ _ _ hk => fun reply => by
      cases reply with
      | unknown => exact hk .unknown
      | answer a => cases a <;> exact hk _)
    (fun op _ hk => by
      cases op with
      | liveToken _ _ _ => exact fun tok => hk tok
      | randomBytes _ => exact fun b => hk b
      | compute _ => exact hk _
      | mem op => exact nomatch op)
    e₀ he₀ r fn₀ ctx auth hm₀
  · trivial
  · unfold Web.signedIn
    split
    · simp only [HandlerM.bind_eq_andThen, HandlerM.run_andThen, HandlerM.run_cmd_eq]
      refine ⟨trivial, fun o => ?_⟩
      cases o with
      | ok sid =>
        dsimp only
        rw [HandlerM.ofOutcome_ok]
        change OAuth.AllCmds _
          (match s.session.make s.keys _ config.session_s.val
              { session := sid, member := Web.memberOf who } with
            | some cookie => .done (Except.ok ((Response.redirect (Web.Routes.home.link ())).setCookie cookie))
            | none => .done (Except.ok (Web.page (Web.Message "Not signed in" "This identity is too long for a session.") 422)))
        split <;> exact trivial
      | aborted _ => exact trivial
      | failed _ => exact trivial
      | unknown _ => exact trivial
    · exact trivial

/-- Every request through `Web.router` satisfies `StoredHeld []`. -/
theorem route_storedHeld {R : Type} (config : Config) (s : Web.Settings)
    (signIn : OAuth.SignIn.Config) (observe : Response → R) (request : Request) :
    StoredHeld [] (route config s signIn observe request) := by
  rw [route, Service.Routes.decide_eq, Service.Routes.task_eq]
  refine RouteStoredHeld.toWorkflow config observe _ _ ?_
  refine Router.forall_routes (Web.router config s signIn) _ (RouteStoredHeld [])
    (fun _ => trivial) (fun f _ h => RouteStoredHeld.mapResponse f h) fun ep hmem eff hrun => ?_
  have hrun' : ∃ r, ep.run (Web.router config s signIn).proxy r = some eff := by
    rcases hrun with h | ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨r, hr⟩ := hrun'
  revert hr
  refine Router.forall_mem_of (P := fun ep => ep.run _ r = some eff → RouteStoredHeld [] eff)
    (fun sub hsub ep hep hr => ?_) ep hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl <;> obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
  · exact SubRouter.mountEndpoint_holds _ e (RouteStoredHeld [])
      (fun _ => trivial) (fun f _ h => RouteStoredHeld.mapResponse f h) (fun _ _ h => h) hr
      fun _ fn ctx auth hm => shelfSub_storedHeld config s e he _ fn ctx auth hm
  · exact SubRouter.mountEndpoint_holds _ e (RouteStoredHeld [])
      (fun _ => trivial) (fun f _ h => RouteStoredHeld.mapResponse f h) (fun _ _ h => h) hr
      fun _ fn ctx auth hm => signInSub_storedHeld config s signIn e he _ fn ctx auth hm

/-! ## `objectStore` (`Outside.ObjectStore.server`) step lemmas -/

private theorem objectStore_receive_sound (d : StoreState) (call : Model.Rpc.Call StoreCall)
    (hd : ObjectStore.Sound d) : ObjectStore.Sound (objectStore.receive d call) := by
  cases hreq : call.request with
  | none => simpa [objectStore, hreq] using hd
  | some req => simpa [objectStore, hreq] using ObjectStore.sound_receive d ⟨call.id, call.deadline_ms, req⟩ hd

private theorem objectStore_receive_heldSent (d : StoreState) (call : Model.Rpc.Call StoreCall)
    (hd : ObjectStore.HeldSent d) : ObjectStore.HeldSent (objectStore.receive d call) := by
  cases hreq : call.request with
  | none => simpa [objectStore, hreq] using hd
  | some req => simpa [objectStore, hreq] using ObjectStore.held_receive d ⟨call.id, call.deadline_ms, req⟩ hd

private theorem objectStore_receive_held (d : StoreState) (call : Model.Rpc.Call StoreCall) :
    (objectStore.receive d call).held = d.held := by
  cases hreq : call.request <;> simp [objectStore, hreq]

private theorem objectStore_answer_sound {d d' : StoreState} {call : Nat} {a : StoreAnswer}
    (hd : ObjectStore.Sound d) (h : objectStore.answer d call a = some d') :
    ObjectStore.Sound d' := by
  simp only [objectStore, Model.Rpc.Server.read_answer] at h
  cases a with
  | head hd' => cases hd' <;> exact ObjectStore.sound_answer d call _ d' hd h
  | stored | deleted | refused => exact ObjectStore.sound_answer d call _ d' hd h

private theorem objectStore_answer_heldSent {d d' : StoreState} {call : Nat} {a : StoreAnswer}
    (hd : ObjectStore.Sound d ∧ ObjectStore.HeldSent d)
    (h : objectStore.answer d call a = some d') :
    ObjectStore.HeldSent d' := by
  simp only [objectStore, Model.Rpc.Server.read_answer] at h
  cases a with
  | head hd' => cases hd' <;> exact ObjectStore.held_answer d call _ d' hd h
  | stored | deleted | refused => exact ObjectStore.held_answer d call _ d' hd h

private theorem objectStore_answer_held_sub {d d' : StoreState} {call : Nat} {a : StoreAnswer}
    (h : objectStore.answer d call a = some d') :
    ∀ k ∈ d.held, k ∈ d'.held := by
  simp only [objectStore, Model.Rpc.Server.read_answer] at h
  cases a with
  | head hd' => cases hd' <;> exact ObjectStore.answer_held_subset h
  | stored | deleted | refused => exact ObjectStore.answer_held_subset h

private theorem objectStore_answer_head_present {d d' : StoreState} {call : Nat}
    {key : S3.Key} {bytes : Bytes}
    (h : objectStore.answer d call (.head (.stored bytes)) = some d')
    (hreq : ∀ p ∈ d.open_, p.call = call → p.request = .head key) :
    d'.held = ObjectStore.insertNew key d.held := by
  simp only [objectStore, Model.Rpc.Server.read_answer, StoreAnswer.modelled] at h
  exact ObjectStore.answer_head_present h hreq

private theorem objectStore_answer_open {d d' : StoreState} {call : Nat} {a : StoreAnswer}
    (h : objectStore.answer d call a = some d') :
    ∀ q ∈ d'.open_, ∃ p ∈ d.open_, q.call = p.call ∧ q.request = p.request := by
  simp only [objectStore, Model.Rpc.Server.read_answer] at h
  cases a with
  | head hd' => cases hd' <;> exact ObjectStore.answer_open_mem h
  | stored | deleted | refused => exact ObjectStore.answer_open_mem h

/-! ## Task-by-task proof via `Service.Tasks.invariant_all` -/

private theorem dbHeld_of_empty_uploads (held : List S3.Key) {db : ShelfDb}
    (h : db.uploads = TableMap.empty) : DbHeld held db := by
  refine ⟨fun k _ hg => ?_, fun k _ hg => ?_⟩
  · rw [h, TableMap.get_empty] at hg; cases hg
  · rw [h, TableMap.get_empty] at hg; cases hg

private def serviceTasks {X R : Type}
    (app : Service.Setup X ShelfDb ShelfError StoreCall StoreAnswer R StoreState Empty)
    (hdb : app.db.uploads = TableMap.empty)
    (houtside : app.outside = objectStore)
    (htaskAt : app.taskAt = none)
    (hinitTask : ∀ x, StoredHeld [] (app.task x)) :
    Service.Tasks app where
  World db d n :=
    ObjectStore.Sound d ∧ ObjectStore.HeldSent d ∧ DbHeld d.held db ∧ ∀ p ∈ d.open_, p.call < n
  Task _ d n seat :=
    StoredHeld d.held seat.left ∧
    ∀ id, seat.call = some id →
      id < n ∧
      ∃ req dl k, seat.left = .call req dl k ∧
        ∀ q, req = some q → ∀ p ∈ d.open_, p.call = id → p.request = q
  Apart _ _ := True
  Txn _ d {_} t := ∀ held', (∀ x ∈ d.held, x ∈ held') → t.Preserves (DbHeld held')
  taskAt_none := htaskAt
  symm _ := trivial
  init := by
    rw [houtside]
    exact ⟨ObjectStore.sound_init, ObjectStore.heldSent_init, dbHeld_of_empty_uploads _ hdb,
      fun _ h => by simp [objectStore] at h⟩
  begin := fun _ _ =>
    ⟨⟨StoredHeld.mono (fun _ h => by cases h) (hinitTask _), fun _ hc => by dsimp only at hc; cases hc⟩,
     fun _ _ => trivial⟩
  done := fun _ _ =>
    ⟨fun _ _ => ⟨⟨StoredHeld.mono (fun _ h => by cases h) (hinitTask _),
        fun _ hc => by dsimp only at hc; cases hc⟩,
      fun _ _ _ => trivial⟩,
     List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial⟩
  query := by
    intro _ _ _ _ _ _ _ _ _ ⟨hsh, hcall⟩ o
    dsimp only at hsh hcall ⊢
    exact ⟨⟨hsh o, fun id hc => by obtain ⟨-, _, _, _, heq, -⟩ := hcall id hc; cases heq⟩,
      fun _ _ => trivial⟩
  watch := by
    intro _ _ _ _ _ _ _ _ _ ⟨hsh, hcall⟩ o
    dsimp only at hsh hcall ⊢
    exact ⟨⟨hsh o, fun id hc => by obtain ⟨-, _, _, _, heq, -⟩ := hcall id hc; cases heq⟩,
      fun _ _ => trivial⟩
  txn := by
    intro _ _ _ _ _ _ _ _ _ ⟨hsh, hcall⟩
    dsimp only at hsh hcall ⊢
    exact ⟨hsh.1,
      fun o _ => ⟨⟨hsh.2 o, fun id hc => by obtain ⟨-, _, _, _, heq, -⟩ := hcall id hc; cases heq⟩,
        fun _ _ => trivial⟩,
      fun _ _ _ _ _ _ _ => ⟨⟨hsh.2 _, fun id hc => by obtain ⟨-, _, _, _, heq, -⟩ := hcall id hc; cases heq⟩,
        fun _ _ _ => trivial⟩⟩
  commit := fun htxn ⟨hs, hh, hdb, hopen⟩ hrun _ =>
    ⟨⟨hs, hh, (htxn _ (fun _ hx => hx)).run_ok hdb hrun, hopen⟩, fun _ hz => hz, fun _ ht => ht⟩
  send := by
    intro db d n x q dl k ⟨hs, hh, hdb, hopen⟩ ⟨hsh, _⟩
    dsimp only at hsh ⊢
    rw [houtside]
    have hheldEq : (objectStore.receive d ⟨n, dl, q⟩).held = d.held := objectStore_receive_held _ _
    refine ⟨⟨objectStore_receive_sound _ _ hs, objectStore_receive_heldSent _ _ hh,
      hheldEq.symm ▸ hdb, fun p hp => ?_⟩,
      ⟨hheldEq.symm ▸ hsh, fun id hid => ?_⟩,
      fun z ⟨hz1, hz2⟩ => ⟨hheldEq.symm ▸ hz1, fun id hid => ?_⟩,
      fun _ _ => trivial,
      fun _ ht => hheldEq.symm ▸ ht⟩
    · cases q with
      | none => exact Nat.lt_succ_of_lt (hopen p hp)
      | some q0 =>
        simp only [objectStore, ObjectStore.receive_open, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hopen p hp)
    · cases hid
      refine ⟨Nat.lt_succ_self _, q, dl, k, rfl, fun q0 hq0 p hp hpid => ?_⟩
      subst hq0
      simp only [objectStore, ObjectStore.receive_open, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rfl
      · exact absurd hpid (Nat.ne_of_lt (hopen p hp))
    · obtain ⟨hlt, req', d', k', heq', hp'⟩ := hz2 id hid
      refine ⟨Nat.lt_succ_of_lt hlt, req', d', k', heq', fun q0 hq0 p hp hpid => ?_⟩
      cases q with
      | none => exact hp' q0 hq0 p hp hpid
      | some q1 =>
        simp only [objectStore, ObjectStore.receive_open, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact absurd hpid.symm (Nat.ne_of_lt hlt)
        · exact hp' q0 hq0 p hp hpid
  answer := by
    intro db d n x id q dl k a d' ⟨hs, hh, hdb, hopen⟩ ⟨hsh, hcall⟩ hans
    dsimp only at hsh hcall ⊢
    rw [houtside] at hans
    have hsub : ∀ y ∈ d.held, y ∈ d'.held := objectStore_answer_held_sub hans
    have hopen' := objectStore_answer_open hans
    refine ⟨⟨objectStore_answer_sound hs hans, objectStore_answer_heldSent ⟨hs, hh⟩ hans,
      dbHeld_mono hsub hdb,
      fun p hp => by obtain ⟨p₀, hp₀, hpc, -⟩ := hopen' p hp; exact hpc.symm ▸ hopen p₀ hp₀⟩,
      ⟨?_, fun _ hc => by cases hc⟩,
      fun z ⟨hz1, hz2⟩ => ⟨StoredHeld.mono hsub hz1, fun id' hid' => ?_⟩,
      fun _ _ => trivial,
      fun _ ht held' hsub' => ht held' fun y hy => hsub' y (hsub y hy)⟩
    · have hstep := hsh (.answer a)
      cases q with
      | none => exact StoredHeld.mono hsub hstep
      | some q0 =>
        cases q0 with
        | head key =>
          cases a with
          | head hd =>
            cases hd with
            | stored bytes =>
              obtain ⟨-, req', d0, k0, heq0, hmatch⟩ := hcall id rfl
              have hreqEq : req' = some (.head key) := by injection heq0 with h; exact h.symm
              have hd'held : d'.held = ObjectStore.insertNew key d.held :=
                objectStore_answer_head_present hans (hmatch (.head key) hreqEq)
              exact hd'held.symm ▸ hstep
            | missing => exact StoredHeld.mono hsub hstep
          | _ => exact StoredHeld.mono hsub hstep
        | _ => exact StoredHeld.mono hsub hstep
    · obtain ⟨hlt, req', d0, k0, heq0, hmatch⟩ := hz2 id' hid'
      refine ⟨hlt, req', d0, k0, heq0, fun q0 hq0 p hp hpid => ?_⟩
      obtain ⟨p₀, hp₀, hpc, hpr⟩ := hopen' p hp
      exact hpr.trans (hmatch q0 hq0 p₀ hp₀ (hpc.symm.trans hpid))
  unanswered := by
    intro _ _ _ _ _ q _ _ _ ⟨hsh, _⟩
    dsimp only at hsh ⊢
    refine ⟨⟨?_, fun _ hc => by cases hc⟩, fun _ _ => trivial⟩
    have hstep := hsh .unknown
    cases q with
    | none => exact hstep
    | some q0 => cases q0 <;> exact hstep
  event := fun _ _ he => nomatch he
  dbCrash := fun h => h

/-! ## Headline theorem -/

/-- **Every upload recorded with a size was answered present by a `head`, so a `put` was sent
under its key.** In every state `Check.Service.model` reaches of any setup from the empty database
against `objectStore` (`Outside.ObjectStore.server`) whose every task is a request through
`Web.router` (`route`), the prune of pending uploads, or an outside call (a browser's `granted`
upload, or an outside `put` or `delete`): under every interleaving of their steps, with crashes,
restarts, database crashes, store calls failed or not answered that commit late or never, and
outside calls refused or unanswered: every upload stored with a size has its object key in
`st.outside.held` (a `head` answered `present`), and by `Outside.ObjectStore.HeldSent` some put
was sent under that key (`st.outside.sent`). The stronger claim that the object is still in the
bucket is false: an outside `delete` may remove it after `head`. -/
theorem listed_held_sent {X R : Type} [BEq X] [LawfulBEq X] (config : Config) (s : Web.Settings)
    (signIn : OAuth.SignIn.Config)
    (app : Service.Setup X ShelfDb ShelfError StoreCall StoreAnswer R StoreState Empty)
    (hdb : app.db.uploads = TableMap.empty)
    (houtside : app.outside = objectStore)
    (htask : ∀ x, (∃ observe request, app.task x = route config s signIn observe request) ∨
      (∃ cutoff_ms, ∃ f : Db.Outcome ShelfError Nat → R,
        app.task x = .txn (prunePending cutoff_ms) fun o => .done (f o)) ∨
      (∃ cutoff_ms, ∃ f : Db.Outcome ShelfError Nat → R,
        app.task x =
          .txn (Auth.Rows.Sessions.pruneBefore ShelfDb.sessionsRef (cutoff_ms / 1000)) fun o =>
            .done (f o)) ∨
      (∃ who at_s, ∃ f : Db.Outcome ShelfError SessionId → R,
        app.task x = .txn (openSession who at_s) fun o => .done (f o)) ∨
      ∃ req deadline_ms, ∃ f : Model.Rpc.Reply StoreAnswer → R,
        app.task x = .call req deadline_ms fun reply => .done (f reply))
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun st =>
      Outside.ObjectStore.HeldSent st.outside ∧
      ∀ k u, st.db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
        Web.objectKey u.id ∈ st.outside.held ∧
          ∃ v, (Web.objectKey u.id, v) ∈ st.outside.sent := by
  have hinitTask : ∀ x, StoredHeld [] (app.task x) := by
    intro x
    rcases htask x with ⟨observe, request, hx⟩ | ⟨cutoff_ms, f, hx⟩ | ⟨cutoff_ms, f, hx⟩ |
      ⟨who, at_s, f, hx⟩ | ⟨req, d, f, hx⟩ <;> rw [hx]
    · exact route_storedHeld config s signIn observe request
    · exact ⟨fun held' _ => prunePending_preserves_dbHeld held' cutoff_ms, fun _ => trivial⟩
    · exact ⟨fun held' _ => pruneSessions_preserves_dbHeld held' cutoff_ms, fun _ => trivial⟩
    · exact ⟨fun held' _ => cmd_preserves_dbHeld config (.openSession who at_s) trivial, fun _ => trivial⟩
    · intro reply
      cases req with
      | none => trivial
      | some q =>
        cases q <;> cases reply with
        | unknown => trivial
        | answer a => cases a with
          | head hd => cases hd <;> trivial
          | _ => trivial
  have hinv := (serviceTasks app hdb houtside htaskAt hinitTask).invariant_all (fun _ => rfl)
  intro st hst
  obtain ⟨-, hheldSent, hdbHeld, -⟩ := (hinv st hst).world
  refine ⟨hheldSent, fun k u hget bytes hstored => ?_⟩
  have hmem := hdbHeld.2 k u hget bytes hstored
  exact ⟨hmem, hheldSent _ hmem⟩

end Shelf
