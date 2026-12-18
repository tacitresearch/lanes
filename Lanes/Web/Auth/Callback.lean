/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.OAuth
public import Lanes.Web.Http.Router

/-!
A sign-in's callback, decided: at each answer of the outside, the refusal or what is asked next,
and the pure `OAuth.subRouter` mounting sign-in and callback endpoints. `Lanes/Web/IO/SignIn.lean`
performs the outbound HTTP exchange.

Use `OAuth.subRouter` in a router for sign-in with another service: it serves `GET
<prefix>/<provider>` and its callback. Instead of: endpoints of the application's own for either.
-/

@[expose] public section

namespace Lanes.OAuth.Callback

open Http

structure Exchange where
  ticket : Ticket
  form : List (String × String)

inductive Ask where
  | keys (issuers : List String) (jwks : String) (token : Jose.Compact) (access : Secret)
  | users (urls : List String) (read : List Json → Except String Identity) (access : Secret)

def exchangedTokens (source : Source) (answered : Except Client.Failure Response) :
    Except Refusal (Ask × Tokens) :=
  match tokenAnswer answered with
  | .error why => .error why
  | .ok tokens =>
    match source with
    | .userApi urls read => .ok (.users urls read tokens.access, tokens)
    | .idToken issuers jwks =>
      match tokens.idToken with
      | none => .error (.idToken (.jose .malformed))
      | some token =>
        match Jose.Compact.read token.reveal with
        | .error why => .error (.idToken (.jose why))
        | .ok c => .ok (.keys issuers jwks c tokens.access, tokens)

def exchanged (source : Source) (answered : Except Client.Failure Response) : Except Refusal Ask :=
  (exchangedTokens source answered).map (·.1)

def expect (settings : Settings) (client : Client) (key : Hmac.Key) (t : Ticket) (now_ms : Nat)
    (issuers : List String) (access : Option Secret := none)
    (maxAge_s : Option Nat := none) (allowedAcrs : List String := []) : IdToken.Expect :=
  { issuers, clientId := client.id, nonce := (t.grant key).nonce, now_s := now_ms / 1000,
    skew_s := settings.skew_s, maxAge_s, allowedAcrs,
    atHash := match access with | some a => .ifPresent a | none => .ignore }

def known (settings : Settings) (client : Client) (key : Hmac.Key) (t : Ticket) (now_ms : Nat)
    (issuers : List String) (keys : List Jose.Jwk) (token : Jose.Compact)
    (access : Option Secret := none) (maxAge_s : Option Nat := none)
    (allowedAcrs : List String := []) :
    Except Refusal Identity :=
  match IdToken.accept keys (expect settings client key t now_ms issuers access maxAge_s allowedAcrs) token with
  | .error why => .error (.idToken why)
  | .ok id => .ok (id.under issuers)

/-- The user API's URL to call next, given the answers so far: none once an answer is refused, or
when every URL has answered, so a sign-in stops at the first failure. -/
def next (urls : List String) (answers : List (Except Client.Failure Response)) : Option String :=
  match answers.mapM userAnswer with
  | .error _ => none
  | .ok _ => urls[answers.length]?

def told (read : List Json → Except String Identity)
    (answers : List (Except Client.Failure Response)) :
    Except Refusal Identity :=
  match answers.mapM userAnswer with
  | .error why => .error why
  | .ok users =>
    match read users with
    | .error why => .error (.userApi why)
    | .ok id => .ok id

/-- Validate the callback query (including RFC 9207 `iss` per `issuerCheck`) and browser-binding
cookie purely before claiming its state in the database and exchanging the authorization code with
the provider. -/
def validate (key : Hmac.Key) (provider : String) (client : Client)
    (now_ms : Nat) (cookie : Option String) (query : List (String × String))
    (issuerCheck : IssuerCheck := .ignore) :
    Except Refusal Exchange :=
  match Answer.read query with
  | .malformed => .error .malformed
  | .error _ none _ => .error .malformed
  | .error e (some state) iss =>
    match check key now_ms provider cookie state with
    | .error why => .error why
    | .ok _ =>
      match checkIssuer issuerCheck iss with
      | .error why => .error why
      | .ok () => .error (.denied e)
  | .code code state iss =>
    match check key now_ms provider cookie state with
    | .error why => .error why
    | .ok t =>
      match checkIssuer issuerCheck iss with
      | .error why => .error why
      | .ok () =>
        .ok { ticket := t, form := tokenForm client code (t.grant key).verifier }

/-- Confirm that a pre-claimed ticket has not expired while exchanging the code and verifying the
identity. -/
def finish (later_ms : Nat) (t : Ticket) (id : Identity) : Except Refusal Identity :=
  if later_ms < t.expires_ms then .ok id else .error .expired

private theorem check_denied {key : Hmac.Key} {now_ms : Nat} {provider : String}
    {cookie : Option String} {state e : String} :
    check key now_ms provider cookie state ≠ .error (.denied e) := by
  unfold check
  repeat' split
  all_goals simp

private theorem checkIssuer_denied {policy : IssuerCheck} {iss : Option String} {e : String} :
    checkIssuer policy iss ≠ .error (.denied e) := by
  cases policy with
  | ignore => simp [checkIssuer]
  | ifPresent issuers =>
    cases iss with
    | none => simp [checkIssuer]
    | some i => by_cases h : i ∈ issuers <;> simp [checkIssuer, h]
  | required issuers =>
    cases iss with
    | none => simp [checkIssuer]
    | some i => by_cases h : i ∈ issuers <;> simp [checkIssuer, h]

/-- A provider's error is told only to the browser whose ticket its state is, and only when the
callback's `iss` parameter satisfies `issuerCheck`. -/
theorem validate_denied {key : Hmac.Key} {provider : String} {client : Client}
    {now_ms : Nat} {cookie : Option String} {query : List (String × String)}
    {issuerCheck : IssuerCheck} {e : String} :
    validate key provider client now_ms cookie query issuerCheck = .error (.denied e) ↔
      ∃ state iss t, Answer.read query = .error e (some state) iss
        ∧ check key now_ms provider cookie state = .ok t
        ∧ IssuerAccepted issuerCheck iss := by
  refine ⟨fun h => ?_, fun ⟨state, iss, t, hq, hc, hi⟩ => by
    simp [validate, hq, hc, checkIssuer_ok_iff.mpr hi]⟩
  unfold validate at h
  split at h
  · cases h
  · cases h
  · rename_i e' state iss hq
    split at h
    · rename_i why hc
      cases h
      exact absurd hc check_denied
    · rename_i t hc
      split at h
      · rename_i why hi
        cases h
        exact absurd hi checkIssuer_denied
      · rename_i hi
        cases h
        exact ⟨state, iss, t, hq, hc, checkIssuer_ok_iff.mp hi⟩
  · split at h
    · rename_i why hc
      cases h
      exact absurd hc check_denied
    · split at h
      · rename_i why hi
        cases h
        exact absurd hi checkIssuer_denied
      · cases h

theorem known_ok_iff {settings : Settings} {client : Client} {key : Hmac.Key} {t : Ticket}
    {now_ms : Nat} {issuers : List String} {keys : List Jose.Jwk} {token : Jose.Compact}
    {access : Option Secret} {maxAge_s : Option Nat} {allowedAcrs : List String}
    {id : Identity} :
    known settings client key t now_ms issuers keys token access maxAge_s allowedAcrs = .ok id ↔
      ∃ verified,
        IdToken.accept keys
            (expect settings client key t now_ms issuers access maxAge_s allowedAcrs) token
          = .ok verified
          ∧ id = verified.under issuers := by
  unfold known
  split <;> rename_i h <;> simp [h, eq_comm]

theorem validate_ok_iff {key : Hmac.Key} {provider : String} {client : Client}
    {now_ms : Nat} {cookie : Option String} {query : List (String × String)}
    {issuerCheck : IssuerCheck} {x : Exchange} :
    validate key provider client now_ms cookie query issuerCheck = .ok x ↔
      ∃ code state iss, Answer.read query = .code code state iss
        ∧ check key now_ms provider cookie state = .ok x.ticket
        ∧ IssuerAccepted issuerCheck iss
        ∧ x.form = tokenForm client code (x.ticket.grant key).verifier := by
  unfold validate
  constructor
  · intro h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
    · rename_i code state iss hq
      split at h
      · cases h
      · rename_i t hc
        split at h
        · cases h
        · rename_i hi
          cases h
          exact ⟨code, state, iss, hq, hc, checkIssuer_ok_iff.mp hi, rfl⟩
  · rintro ⟨code, state, iss, hq, hc, hi, hf⟩
    obtain ⟨t, form⟩ := x
    simp_all [checkIssuer_ok_iff.mpr hi]

/-- A validated callback whose code exchange and ID token verification succeed before `later_ms`
is accepted only with the ticket of its browser's cookie, for the callback's state and provider,
with an `iss` parameter satisfying `issuerCheck` (RFC 9207), before it expires at `later_ms`, and
with a verified ID token matching the ticket's nonce, access-token hash, `max_age`, and `acr`. -/
theorem accepted_of_validate {key : Hmac.Key} {provider : String} {client : Client}
    {now_ms later_ms : Nat} {cookie : Option String}
    {query : List (String × String)} {issuerCheck : IssuerCheck} {x : Exchange}
    {settings : Settings} {issuers : List String} {keys : List Jose.Jwk} {token : Jose.Compact}
    {access : Option Secret} {maxAge_s : Option Nat} {allowedAcrs : List String}
    {id signedIn : Identity}
    (h1 : validate key provider client now_ms cookie query issuerCheck = .ok x)
    (h2 : known settings client key x.ticket now_ms issuers keys token access maxAge_s allowedAcrs = .ok id)
    (h3 : finish later_ms x.ticket id = .ok signedIn) :
    (∃ c, cookie = some c ∧ Ticket.ofCookie key now_ms c = some x.ticket)
      ∧ (Answer.read query).state = some x.ticket.state ∧ x.ticket.provider = provider
      ∧ IssuerAccepted issuerCheck (Answer.read query).iss
      ∧ later_ms < x.ticket.expires_ms ∧ token.verify keys = .ok ()
      ∧ ∃ claims, IdToken.Claims.read token.payload = some claims
        ∧ IdToken.Accepted
            (expect settings client key x.ticket now_ms issuers access maxAge_s allowedAcrs)
            claims token.alg
        ∧ signedIn = claims.identity.under issuers := by
  obtain ⟨code, state, iss, hq, hc, hiss, -⟩ := validate_ok_iff.mp h1
  obtain ⟨hcookie, hstate, hprovider, -⟩ := check_ok hc
  obtain ⟨verified, hv, rfl⟩ := known_ok_iff.mp h2
  obtain ⟨hsigned, claims, hread, hclaims, rfl⟩ := IdToken.accept_ok_iff.mp hv
  unfold finish at h3
  split at h3
  · rename_i hlt
    cases h3
    exact ⟨hcookie, by simp [hq, Answer.state, hstate], hprovider,
      by simp [hq, Answer.iss, hiss], hlt, hsigned,
      claims, hread, hclaims, rfl⟩
  · cases h3

end Lanes.OAuth.Callback

namespace Lanes.OAuth

open Http

universe v

/-- Modelled outside call issued by `OAuth.subRouter` after durably claiming `exchange.ticket.state`
in `App.Writes`: exchanges the authorization code and verifies the provider's identity response. -/
structure Call where
  provider : String
  exchange : Callback.Exchange

abbrev CallReply := Except Refusal Identity

structure SignIn.Config where
  providers : List (Provider × Client)
  settings : Settings := {}
  /-- Explicit HMAC key for signing browser-binding tickets (shared across instances). -/
  key : Hmac.Key
  /-- The cookie that binds a sign-in to the browser it was begun in, `__Host-` before it when
  `secure`. -/
  cookie : String := "lanes-sign-in"
  /-- Whether HTTPS is required for provider URLs and the binding cookie; `false` only to test
  against a local HTTP server. -/
  secure : Bool := true
  http : Http.Client.Config := {}

namespace SignIn

/-- The cookie that binds a sign-in to the browser (`OAuth.bindingCookie`). -/
def Config.binding (cfg : SignIn.Config) : Http.SealedCookie Ticket :=
  bindingCookie cfg.cookie cfg.secure cfg.settings

/-- `Set-Cookie` header pair clearing the browser-binding ticket cookie (`Max-Age=0`). -/
def clearCookieHeader (cfg : SignIn.Config) : String × String :=
  ("set-cookie", cfg.binding.clear.header)

/-- Clear the browser-binding ticket cookie on `r`. -/
def clearCookie (cfg : SignIn.Config) (r : Http.Response) : Http.Response :=
  clearCookieResponse cfg.binding r

end SignIn

/-- Where `subRouter`, `beginRoute` and `callbackRoute` put the sign-in unless told otherwise. -/
def defaultPrefix : List String := ["sign-in"]

/-- The route `subRouter` mounted at `prefixSegs` begins a sign-in at: a link to it, with a
provider's name, signs in with that provider. -/
def beginRoute (prefixSegs : List String := defaultPrefix)
    (prefixClean : ∀ seg ∈ prefixSegs, Http.Segment.Clean seg := by decide +revert) :
    Http.Route Http.Slug :=
  (Http.Route.get .slug).under prefixSegs prefixClean

/-- The route of a provider's callback under `subRouter` mounted at `prefixSegs`: the redirect
URI to register with the provider is the public origin followed by its link. -/
def callbackRoute (prefixSegs : List String := defaultPrefix)
    (prefixClean : ∀ seg ∈ prefixSegs, Http.Segment.Clean seg := by decide +revert) :
    Http.Route Http.Slug :=
  (Http.Route.get (.slug </ "callback")).under prefixSegs prefixClean

/-- Mountable `Http.SubRouter` serving `GET /<prefixSegs>/<provider>` and
`GET /<prefixSegs>/<provider>/callback` (`beginRoute`, `callbackRoute`): draws random ticket bytes via `HandlerM.randomBytes`,
validates the callback ticket purely (`Callback.validate`), claims `ticket.state` in `App.Writes` via
`claimState` (`TxnM`) *before* exchanging the authorization code via modelled `OAuth.Call`
(`Handler.call`), clears the binding cookie, and delegates session creation / redirect to
`onSignedIn` (or refusal rendering to `onRefused`). Compose into a wider call algebra with
`SubRouter.mapCall`.

The callback's handler clears the binding cookie on every answer where a retry of that callback
cannot succeed, and on no other: a `claimState` that failed changed nothing, so its `503`
(`formatError`'s) keeps the cookie, and the same callback again signs in. Its abort (`onAbort`),
every refusal, an unknown provider, and a `claimState` whose outcome is unknown (`504`: the state
may be claimed) clear it. After the state is claimed, a retry is refused as used: a token exchange
that is not answered, or a failed store call in `onSignedIn`, is the refusal `.unfinished`, to
begin again; one in `onSignedIn` whose outcome is unknown may have signed the user in, so it is a
`504` that says to check before beginning again. `formatError` answers the sub-router's other
errors (`begin`'s and the guard's) and leaves the cookie, which a sign-in under way in another tab
holds.

Its `name`, the sub-router's identity in a router and the stem of its two endpoints' names
(`<name>.begin`, `<name>.callback`), defaults to `prefixSegs` joined by `/`, which no segment
holds (`Http.Segment.Clean`), so sign-ins at different prefixes have different names; with no
prefix it is `sign-in`. Give `name` where two would still coincide: a server does not start
on two sub-routers of one name. -/
def subRouter {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {L : Type → Type}
    (cfg : SignIn.Config)
    (prefixSegs : List String := defaultPrefix)
    (prefixClean : ∀ seg ∈ prefixSegs, Http.Segment.Clean seg := by decide +revert)
    (name : String := if prefixSegs.isEmpty then "sign-in" else "/".intercalate prefixSegs)
    (claimState : String → Int64 → Cmd Bool)
    (onAbort : E → Http.Response := fun _ => Http.Response.text "sign-in failed" 500)
    (onSignedIn : String → Identity → Http.Ctx Unit →
      Http.HandlerM.Of S E Cmd Empty Empty L Http.Response)
    (onRefused : String → Refusal → Http.Ctx Unit → Http.Response :=
      fun _ why _ => refusedResponse why)
    (formatError : Http.Request → Nat → String → Http.Response := Http.formatError) :
    Http.SubRouter S E Cmd Unit Unit Call CallReply Unit L :=
  let policy : Http.RoutePolicy := { csrf := false }
  let clear (r : Http.Response) : Http.Response := SignIn.clearCookie cfg r
  let maySignedIn := "sign-in outcome unknown: you may be signed in; look before beginning again"
  { name
    prefixSegs
    prefixClean
    formatError
    endpoints := [
      Http.Endpoint.read s!"{name}.begin" (beginRoute []) .anon (policy := policy)
        fun r =>
          match cfg.providers.find? (·.1.name == r.captures.text) with
          | none => return Http.Response.text "not found\n" 404
          | some (p, c) => do
            let seed ← Http.HandlerM.randomBytes 32
            match OAuth.begin cfg.settings cfg.key p c r.request.arrived_ms seed.val with
            | some (url, ticket) =>
              return OAuth.beginResponse cfg.binding url ticket
            | none => return Http.Response.text "sign-in cookie too large\n" 500,
      Http.Endpoint.writeGet s!"{name}.callback"
        (callbackRoute []) .anon (policy := policy)
        fun r => do
          match cfg.providers.find? (·.1.name == r.captures.text) with
          | none => return clear (Http.Response.text "not found\n" 404)
          | some (p, c) =>
            let cookie := r.request.cookie? cfg.binding.cookieName
            let now_ms := r.request.arrived_ms
            match Callback.validate cfg.key p.name c now_ms cookie r.request.query p.effectiveIssuerCheck with
            | .error why => return clear (onRefused p.name why r)
            | .ok x =>
              let claim : Http.RouteM.Of S E Cmd Call CallReply L (Db.Outcome E Bool) :=
                Http.RouteM.runCmd (claimState x.ticket.state (Int64.ofNat x.ticket.expires_ms))
              match ← (monadLift claim : Http.HandlerM.Of S E Cmd Call CallReply L _) with
              | .aborted e => return clear (onAbort e)
              -- Nothing changed: the cookie stays, and the same callback again signs in.
              | .failed _ => Http.HandlerM.fail .failed
              | .unknown _ => return clear (Http.StoreFault.unknown.response formatError r.request)
              | .ok false => return clear (onRefused p.name .used r)
              | .ok true =>
                match ← Http.HandlerM.call ⟨p.name, x⟩ cfg.http.timeout_ms with
                -- Nothing was written to the application, and the state is spent.
                | .unknown => return clear (onRefused p.name .unfinished r)
                | .answer (.error why) => return clear (onRefused p.name why r)
                | .answer (.ok id) =>
                  let signedIn : Http.RouteM.Of S E Cmd Call CallReply L (Except Http.StoreFault Http.Response) :=
                    (Http.HandlerM.run (onSignedIn p.name id r)).mapCall Empty.elim (fun _ => .unknown)
                  match ← (monadLift signedIn : Http.HandlerM.Of S E Cmd Call CallReply L _) with
                  | .ok resp => return clear resp
                  | .error .failed => return clear (onRefused p.name .unfinished r)
                  | .error .unknown => return clear (formatError r.request 504 maySignedIn)
    ] }

section SubRouterFields
variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {L : Type → Type} (cfg : SignIn.Config)
  (prefixSegs : List String) (prefixClean : ∀ seg ∈ prefixSegs, Http.Segment.Clean seg) (name : String)
  (claimState : String → Int64 → Cmd Bool) (onAbort : E → Http.Response)
  (onSignedIn : String → Identity → Http.Ctx Unit → Http.HandlerM.Of S E Cmd Empty Empty L Http.Response)
  (onRefused : String → Refusal → Http.Ctx Unit → Http.Response)
  (formatError : Http.Request → Nat → String → Http.Response)

/-- The sign-in's routes are under its prefix. -/
@[simp] theorem subRouter_prefixSegs :
    (subRouter cfg prefixSegs prefixClean name claimState onAbort onSignedIn onRefused
      formatError).prefixSegs = prefixSegs := rfl
@[simp] theorem subRouter_name :
    (subRouter cfg prefixSegs prefixClean name claimState onAbort onSignedIn onRefused
      formatError).name = name := rfl
/-- The sign-in authenticates no one: its scheme is the default, which reads no credential. -/
@[simp] theorem subRouter_auth :
    (subRouter cfg prefixSegs prefixClean name claimState onAbort onSignedIn onRefused
      formatError).auth = {} := rfl
@[simp] theorem subRouter_cors :
    (subRouter cfg prefixSegs prefixClean name claimState onAbort onSignedIn onRefused
      formatError).cors = none := rfl

/-- Every command anywhere in a `RouteM` tree (across all outcomes and replies) satisfies `Allowed`. -/
def AllCmds {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A α : Type} {L : Type → Type}
    (Allowed : ∀ {β : Type}, Cmd β → Prop) : Http.RouteM.Of S E Cmd C A L α → Prop
  | .done _ => True
  | .query _ k => ∀ o, AllCmds Allowed (k o)
  | .watch _ k => ∀ o, AllCmds Allowed (k o)
  | .txn c k => Allowed c ∧ ∀ o, AllCmds Allowed (k o)
  | .call _ _ k => ∀ r, AllCmds Allowed (k r)
  | .offload _ k => ∀ x, AllCmds Allowed (k x)

/-- Every endpoint of `subRouter` issues only `claimState` and whatever commands `onSignedIn`
issues, and ends only in `.done (.response _)` (never streams or WebSockets). -/
theorem subRouter_holds (Allowed : ∀ {β : Type}, Cmd β → Prop)
    (hclaim : ∀ s e, Allowed (claimState s e))
    (honSignedIn : ∀ p id ctx, AllCmds Allowed (Http.HandlerM.run (onSignedIn p id ctx)))
    (P : Http.RouteM.Of S E Cmd Call CallReply L (Http.RouteResult S E Cmd Call CallReply L) → Prop)
    (hd : ∀ resp, P (.done (.response resp)))
    (hquery : ∀ {β} (q : Db.QueryM S E β) k, (∀ o, P (k o)) → P (.query q k))
    (hwatch : ∀ {β} (q : Db.QueryM S E β) k, (∀ o, P (k o)) → P (.watch q k))
    (htxn : ∀ {β} (c : Cmd β) k, Allowed c → (∀ o, P (k o)) → P (.txn c k))
    (hcall : ∀ req dl k, (∀ r, P (k r)) → P (.call req dl k))
    (hoff : ∀ {β} (op : Http.OffloadOp L β) k, (∀ x, P (k x)) → P (.offload op k)) :
    ∀ e ∈ (subRouter cfg prefixSegs prefixClean name claimState onAbort onSignedIn onRefused
      formatError).endpoints, ∀ r fn ctx auth, e.match? r = some fn →
      P (fn formatError ctx auth) := by
  have allBind : ∀ {α β : Type} {C A : Type}
      (p : Http.RouteM.Of S E Cmd C A L α) (k : α → Http.RouteM.Of S E Cmd C A L β),
      AllCmds Allowed p → (∀ a, AllCmds Allowed (k a)) → AllCmds Allowed (p.bind k) := by
    intro α β C A p k hp hk
    induction p with
    | done a => exact hk a
    | query _ _ ih => exact fun o => ih o (hp o)
    | watch _ _ ih => exact fun o => ih o (hp o)
    | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
    | call _ _ _ ih => exact fun r => ih r (hp r)
    | offload _ _ ih => exact fun x => ih x (hp x)
  have hbind : ∀ {α β : Type}
      (m : Http.HandlerM.Of S E Cmd Call CallReply L α)
      (f : α → Http.HandlerM.Of S E Cmd Call CallReply L β),
      AllCmds Allowed (Http.HandlerM.run m) →
      (∀ a, AllCmds Allowed (Http.HandlerM.run (f a))) →
      AllCmds Allowed (Http.HandlerM.run (m >>= f)) := by
    intro α β m f hm hf
    rw [Http.HandlerM.run_bind]
    exact allBind _ _ hm fun r => by cases r with | error _ => trivial | ok a => exact hf a
  have liftRead : ∀ (fmt : Http.Request → Nat → String → Http.Response) (req : Http.Request)
      (m : Http.ReadHandlerM.Of S E Call CallReply L Http.Response),
      P ((Http.HandlerM.answer (Cmd := Cmd) fmt req m).mapCmd (fun c => nomatch c)) := by
    intro fmt req m
    rw [Http.HandlerM.answer_eq]
    suffices ∀ (e : Http.Effects)
        (p : Http.RouteM.Of S E Db.NoCmd Call CallReply L (Except Http.StoreFault Http.Response)),
        P ((Http.HandlerM.bindFrom e p fun e' r => .done (Http.HandlerM.answered fmt req e' r)).mapCmd
          (fun c => nomatch c)) from this .clean (Http.HandlerM.run m)
    intro e p
    induction p generalizing e with
    | done a => cases a <;> exact hd _
    | query _ _ ih => exact hquery _ _ fun o => ih o e
    | watch _ _ ih => exact hwatch _ _ fun o => ih o e
    | txn c _ => exact nomatch c
    | call _ _ _ ih => exact hcall _ _ _ fun r => ih r _
    | offload _ _ ih => exact hoff _ _ fun x => ih x e
  have liftWrite : ∀ (fmt : Http.Request → Nat → String → Http.Response) (req : Http.Request)
      (m : Http.HandlerM.Of S E Cmd Call CallReply L Http.Response),
      AllCmds Allowed (Http.HandlerM.run m) →
      P (Http.HandlerM.answer fmt req m) := by
    intro fmt req m hm'
    rw [Http.HandlerM.answer_eq]
    suffices ∀ (e : Http.Effects)
        (p : Http.RouteM.Of S E Cmd Call CallReply L (Except Http.StoreFault Http.Response)),
        AllCmds Allowed p →
        P (Http.HandlerM.bindFrom e p fun e' r => .done (Http.HandlerM.answered fmt req e' r)) from
      this .clean (Http.HandlerM.run m) hm'
    intro e p hp
    induction p generalizing e with
    | done a => cases a <;> exact hd _
    | query _ _ ih => exact hquery _ _ fun o => ih o e (hp o)
    | watch _ _ ih => exact hwatch _ _ fun o => ih o e (hp o)
    | txn c _ ih => exact htxn c _ hp.1 fun o => ih o _ (hp.2 o)
    | call _ _ _ ih => exact hcall _ _ _ fun r => ih r _ (hp r)
    | offload _ _ ih => exact hoff _ _ fun x => ih x e (hp x)
  have hmapCall : ∀ {α : Type} (p : Http.RouteM.Of S E Cmd Empty Empty L α),
      AllCmds Allowed p →
      AllCmds Allowed (p.mapCall (Empty.elim (C := Call)) (fun (_ : Rpc.Reply CallReply) => .unknown)) := by
    intro α p hp
    induction p with
    | done _ => trivial
    | query _ _ ih => exact fun o => ih o (hp o)
    | watch _ _ ih => exact fun o => ih o (hp o)
    | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
    | call c _ _ => exact Empty.elim c
    | offload _ _ ih => exact fun x => ih x (hp x)
  intro e he r fn ctx auth hm
  simp only [subRouter, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Http.Endpoint.read_holds _ _ _ _ _ _ P hd hm _ ctx auth fun _ _ _ _ => liftRead _ _ _
  · exact Http.Endpoint.writeGet_holds _ _ _ _ _ _ P hd hm _ ctx auth fun _ _ _ _ =>
      liftWrite _ _ _ (by
        dsimp only
        split
        · exact trivial
        · split
          · exact trivial
          · refine hbind _ _ (by
              simp only [Http.HandlerM.run_monadLift, Http.RouteM.runCmd, Db.Workflow.Of.map_eq_bind]
              exact ⟨hclaim _ _, fun _ => trivial⟩) fun o => ?_
            cases o with
            | aborted _ => exact trivial
            | failed _ => exact trivial
            | unknown _ => exact trivial
            | ok b =>
              cases b with
              | false => exact trivial
              | true =>
                refine hbind _ _ (by simp [Http.HandlerM.run_call, AllCmds]) fun r => ?_
                cases r with
                | unknown => exact trivial
                | answer res =>
                  cases res with
                  | error _ => exact trivial
                  | ok id =>
                    refine hbind _ _ (by
                      rw [Http.HandlerM.run_monadLift, Db.Workflow.Of.map_eq_bind]
                      exact allBind _ _ (hmapCall _ (honSignedIn _ id _)) fun _ => trivial) fun r' => ?_
                    cases r' with
                    | ok _ => exact trivial
                    | error f => cases f <;> exact trivial)

end SubRouterFields

end Lanes.OAuth
