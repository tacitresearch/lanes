/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.OAuth

/-!
A sign-in's callback, decided: at each answer of the outside, the refusal or what is asked next.
`Lanes/Web/IO/SignIn.lean` asks it.
-/

@[expose] public section

namespace Lanes.OAuth.Callback

open Http

structure Exchange where
  ticket : Ticket
  form : List (String × String)

inductive Ask where
  | keys (issuers : List String) (jwks : String) (token : Jose.Compact)
  | users (urls : List String) (read : List Json → Except String Identity) (access : Secret)

def exchanged (source : Source) (answered : Except Client.Failure Response) : Except Refusal Ask :=
  match tokenAnswer answered with
  | .error why => .error why
  | .ok tokens =>
    match source with
    | .userApi urls read => .ok (.users urls read tokens.access)
    | .idToken issuers jwks =>
      match tokens.idToken with
      | none => .error (.idToken (.jose .malformed))
      | some token =>
        match Jose.Compact.read token.reveal with
        | .error why => .error (.idToken (.jose why))
        | .ok c => .ok (.keys issuers jwks c)

def expect (settings : Settings) (client : Client) (key : Hmac.Key) (t : Ticket) (now_ms : Nat)
    (issuers : List String) : IdToken.Expect :=
  { issuers, clientId := client.id, nonce := (t.grant key).nonce, now_s := now_ms / 1000,
    skew_s := settings.skew_s }

def known (settings : Settings) (client : Client) (key : Hmac.Key) (t : Ticket) (now_ms : Nat)
    (issuers : List String) (keys : List Jose.Jwk) (token : Jose.Compact) :
    Except Refusal Identity :=
  match IdToken.accept keys (expect settings client key t now_ms issuers) token with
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

/-- Validate the callback and atomically claim its state in `used` *before* exchanging the
authorization code with the provider, preventing concurrent replay races against the IdP. -/
def claim (key : Hmac.Key) (limit : Nat) (provider : String) (client : Client) (used : Used)
    (now_ms : Nat) (cookie : Option String) (query : List (String × String)) :
    Except Refusal Exchange × Used :=
  match Answer.read query with
  | .malformed => (.error .malformed, used)
  | .error _ none => (.error .malformed, used)
  | .error e (some state) =>
    match check key now_ms provider cookie state with
    | .error why => (.error why, used)
    | .ok _ => (.error (.denied e), used)
  | .code code state =>
    match check key now_ms provider cookie state with
    | .error why => (.error why, used)
    | .ok t =>
      match used.claim limit now_ms t with
      | (used', .error why) => (.error why, used')
      | (used', .ok ()) =>
        (.ok { ticket := t, form := tokenForm client code (t.grant key).verifier }, used')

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

private theorem used_claim_denied {used : Used} {limit now_ms : Nat} {t : Ticket} {e : String} :
    (used.claim limit now_ms t).2 ≠ .error (.denied e) := fun h => by
  unfold Used.claim at h; dsimp only at h
  repeat' split at h
  all_goals cases h

/-- A provider's error is told only to the browser whose ticket its state is. -/
theorem claim_denied {key : Hmac.Key} {limit : Nat} {provider : String} {client : Client}
    {used after : Used} {now_ms : Nat} {cookie : Option String} {query : List (String × String)}
    {e : String} :
    claim key limit provider client used now_ms cookie query = (.error (.denied e), after) ↔
      after = used ∧ ∃ state t, Answer.read query = .error e (some state)
        ∧ check key now_ms provider cookie state = .ok t := by
  refine ⟨fun h => ?_, fun ⟨ha, state, t, hq, hc⟩ => by subst ha; simp [claim, hq, hc]⟩
  unfold claim at h
  split at h
  · cases h
  · cases h
  · rename_i e' state hq
    split at h
    · rename_i why hc
      cases h
      exact absurd hc check_denied
    · rename_i t hc
      cases h
      exact ⟨rfl, state, t, hq, hc⟩
  · split at h
    · rename_i why hc
      cases h
      exact absurd hc check_denied
    · split at h
      · rename_i used' why hu
        cases h
        exact absurd (congrArg Prod.snd hu) used_claim_denied
      · cases h

theorem known_ok_iff {settings : Settings} {client : Client} {key : Hmac.Key} {t : Ticket}
    {now_ms : Nat} {issuers : List String} {keys : List Jose.Jwk} {token : Jose.Compact}
    {id : Identity} :
    known settings client key t now_ms issuers keys token = .ok id ↔
      ∃ verified,
        IdToken.accept keys
            { issuers, clientId := client.id, nonce := (t.grant key).nonce, now_s := now_ms / 1000,
              skew_s := settings.skew_s } token
          = .ok verified
          ∧ id = verified.under issuers := by
  unfold known
  split <;> rename_i h <;> simp only [expect] at h <;> simp [h, eq_comm]

theorem claim_ok_iff {key : Hmac.Key} {limit : Nat} {provider : String} {client : Client}
    {used after : Used} {now_ms : Nat} {cookie : Option String} {query : List (String × String)}
    {x : Exchange} :
    claim key limit provider client used now_ms cookie query = (.ok x, after) ↔
      ∃ code state, Answer.read query = .code code state
        ∧ check key now_ms provider cookie state = .ok x.ticket
        ∧ used.claim limit now_ms x.ticket = (after, .ok ())
        ∧ x.form = tokenForm client code (x.ticket.grant key).verifier := by
  unfold claim
  constructor
  · intro h
    split at h
    · cases h
    · cases h
    · split at h <;> cases h
    · rename_i code state hq
      split at h
      · cases h
      · rename_i t hc
        split at h
        · cases h
        · rename_i used' hu
          cases h
          exact ⟨code, state, hq, hc, hu, rfl⟩
  · rintro ⟨code, state, hq, hc, hu, hf⟩
    obtain ⟨t, form⟩ := x
    simp_all

/-- A sign-in whose state is claimed before exchanging the code is accepted only with the ticket
of its browser's cookie, for the callback's state and provider, claimed once in `used`, before it
expires at `later_ms`, and with a verified ID token matching the ticket's nonce. -/
theorem accepted_of_claim {key : Hmac.Key} {limit : Nat} {provider : String} {client : Client}
    {used after : Used} {now_ms later_ms : Nat} {cookie : Option String}
    {query : List (String × String)} {x : Exchange} {settings : Settings} {issuers : List String}
    {keys : List Jose.Jwk} {token : Jose.Compact} {id signedIn : Identity}
    (h1 : claim key limit provider client used now_ms cookie query = (.ok x, after))
    (h2 : known settings client key x.ticket now_ms issuers keys token = .ok id)
    (h3 : finish later_ms x.ticket id = .ok signedIn) :
    (∃ c, cookie = some c ∧ Ticket.ofCookie key now_ms c = some x.ticket)
      ∧ (Answer.read query).state = some x.ticket.state ∧ x.ticket.provider = provider
      ∧ used.claim limit now_ms x.ticket = (after, .ok ())
      ∧ later_ms < x.ticket.expires_ms ∧ token.verify keys = .ok ()
      ∧ ∃ claims, IdToken.Claims.read token.payload = some claims
        ∧ IdToken.Accepted
            { issuers, clientId := client.id, nonce := (x.ticket.grant key).nonce, now_s := now_ms / 1000,
              skew_s := settings.skew_s }
            claims
        ∧ signedIn = claims.identity.under issuers := by
  obtain ⟨code, state, hq, hc, hclaim, -⟩ := claim_ok_iff.mp h1
  obtain ⟨hcookie, hstate, hprovider, -⟩ := check_ok hc
  obtain ⟨verified, hv, rfl⟩ := known_ok_iff.mp h2
  obtain ⟨hsigned, claims, hread, hclaims, rfl⟩ := IdToken.accept_ok_iff.mp hv
  unfold finish at h3
  split at h3
  · rename_i hlt
    cases h3
    exact ⟨hcookie, by simp [hq, Answer.state, hstate], hprovider, hclaim, hlt, hsigned,
      claims, hread, hclaims, rfl⟩
  · cases h3

end Lanes.OAuth.Callback
