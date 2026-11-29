/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Stripe
import Tests.Oracle.Basic

/-!
The Stripe client against Stripe's Python library (`oracles/stripe`).

- `request`: the request `Stripe.call` writes for a payment against the one the library sends
  for the same payment: the method, the path, the bearer token, the idempotency key, the content
  type, and the form's fields in order. Python's `parse_qsl` reads our body as the same fields.
- `verify`: `Stripe.verified` against `WebhookSignature.verify_header` on headers signed, signed
  with another secret, with several signatures, and edited.
-/

namespace Tests.Oracle.Stripe

open Lanes Lanes.Http Lanes.Stripe Tests.Oracle

/-! ## The request -/

structure Ask where
  secret : String
  key : String
  create : Create

def Ask.call (a : Ask) : Client.Call := Stripe.call { secret := ⟨a.secret⟩ } a.key a.create

def pairsJson (pairs : List (String × String)) : Json :=
  .arr (pairs.map fun (k, v) => Json.arr #[.str k, .str v]).toArray

def Ask.json (a : Ask) : Json :=
  Json.mkObj [("secret", a.secret), ("key", a.key), ("amount", a.create.amount),
    ("currency", a.create.currency), ("metadata", pairsJson a.create.metadata),
    ("method", a.create.method), ("customer", (a.create.customer.map Json.str).getD .null),
    ("body", (String.fromUTF8? a.call.request.body).getD "")]

def str (j : Json) (name : String) : Except String String := do (← j.getObjVal? name).getStr?

def readAsk (j : Json) : Except String Ask := do
  let metadata ← (← (← j.getObjVal? "metadata").getArr?).toList.mapM fun pair => do
    match (← pair.getArr?).toList with
    | [k, v] => return (← k.getStr?, ← v.getStr?)
    | _ => throw "a pair"
  return { secret := ← str j "secret", key := ← str j "key"
           create := { amount := ← (← j.getObjVal? "amount").getNat?, currency := ← str j "currency",
                       method := ← str j "method", customer := (str j "customer").toOption, metadata } }

def requestAnswer (j : Json) : Answer := do
  let a ← (readAsk j).toOption
  let r := a.call.request
  return Json.mkObj [("method", (SigV4.verb r.method).toLower), ("path", r.target),
    ("authorization", (r.header? "authorization").getD ""), ("key", (r.header? keyHeader).getD ""),
    ("content-type", (r.header? "content-type").getD ""),
    ("fields", pairsJson a.create.fields), ("read", pairsJson a.create.fields)]

def texts : List String :=
  ["7", "", "a b", "x&y=z", "é", "100%", "a+b", "line\nbreak", "[1]", "\"q\"", "~._-", "/?#"]

def names : List String := ["order", "customer id", "a&b", "k=v", "é", "x[y]", "plus+", "%41"]

def genAsk : Gen Ask := do
  let count ← Gen.below 4
  let from_ ← Gen.below names.length
  let metadata ← ((names.drop from_).take count).mapM fun k => return (k, ← Gen.pick texts)
  let amount ← match ← Gen.below 4 with
    | 0 => Gen.pick [1, 50, 99999999, 2 ^ 63]
    | _ => Gen.below 1000000
  return { secret := ← Gen.pick ["sk_test_abc", "sk_test_51Mz"], key := ← Gen.pick ["shop:7", "k", "a b", "é:1"]
           create := { amount, currency := ← Gen.pick ["usd", "eur", "gbp", "jpy"], metadata
                       method := ← Gen.pick ["pm_card_visa", "pm x&y", "pm_1Qé"]
                       customer := ← Gen.pick [none, some "cus_Nffrf", some "cus a&b"] } }

/-! ## A webhook's signature -/

structure Check where
  payload : String
  header : String
  secret : String
  tolerance : Nat
  now : Nat

def Check.json (c : Check) : Json :=
  Json.mkObj [("payload", c.payload), ("header", c.header), ("secret", c.secret),
    ("tolerance", c.tolerance), ("now", c.now)]

def readCheck (j : Json) : Except String Check := do
  return { payload := ← str j "payload", header := ← str j "header", secret := ← str j "secret",
           tolerance := ← (← j.getObjVal? "tolerance").getNat?, now := ← (← j.getObjVal? "now").getNat? }

def Check.verified (c : Check) : Bool :=
  Stripe.verified ⟨c.secret⟩ c.tolerance c.now c.header c.payload.toUTF8

def verifyAnswer (j : Json) : Answer := (readCheck j).toOption.map fun c => .bool c.verified

def payloads : List String :=
  ["{}", "{\"id\":\"evt_1\",\"type\":\"payment_intent.succeeded\"}", "", "é %d %s", "a\nb"]

def headerChars : List Char := "t=v1,0123456789abcdef +-_".toList

def genCheck : Gen Check := do
  let payload ← Gen.pick payloads
  let secret ← Gen.pick ["whsec_test", "whsec_Ab12", "s"]
  let t ← match ← Gen.below 4 with
    | 0 => Gen.pick [0, 1, 2 ^ 31, 2 ^ 63]
    | _ => pure (1700000000 + (← Gen.below 100000))
  let sign (s : String) := signature ⟨s⟩ t payload.toUTF8
  let header ← match ← Gen.below 6 with
    | 0 => pure s!"t={t},v1={sign "another"}"
    | 1 => pure s!"t={t},v1={sign "another"},v1={sign secret},v0={sign secret}"
    | 2 => pure s!"t={t},v0={sign secret}"
    | 3 => pure s!"v1={sign secret},t={t},t=5"
    | _ => pure s!"t={t},v1={sign secret}"
  let header ← if ← Gen.chance 30 then Gen.mutate headerChars header else pure header
  let tolerance ← Gen.pick [1, 300, 600]
  let now := t + (← Gen.below 700) - (← Gen.pick [0, 0, 5])
  return { payload, header, secret, tolerance, now }

/-! ## The package -/

def answer (c : Case) : Answer := do
  let j ← ((String.fromUTF8? c.input).bind fun s => (Json.parse s).toOption)
  if c.op == "request" then requestAnswer j else verifyAnswer j

def case : Gen Case := do
  if ← Gen.chance 30 then return ⟨"request", (← genAsk).json.compress.toUTF8⟩
  else return ⟨"verify", (← genCheck).json.compress.toUTF8⟩

def edges : List Case :=
  let body := "{\"id\":\"evt_1\"}"
  let sig := signature ⟨"whsec_test"⟩ 1000 body.toUTF8
  [ ⟨"request", ({ secret := "sk_test_abc", key := "shop:7"
                   create := { amount := 500, currency := "usd", metadata := [("order", "7")]
                               method := "pm_card_visa" } } : Ask).json.compress.toUTF8⟩,
    ⟨"request", ({ secret := "sk_test_abc", key := "k"
                   create := { amount := 1, currency := "eur", method := "pm_1", customer := some "cus_1" } } :
      Ask).json.compress.toUTF8⟩ ]
  ++ [s!"t=1000,v1={sig}", s!"t=1000,v1={sig},v1=00", "t=1000", s!"v1={sig}", "", s!"t=1000,v1={sig}=x",
      s!"t=1000=7,v1={sig}", s!"t,t=1000,v1={sig}", s!"t=1000,v1,v1={sig}", s!"t= 1000,v1={sig}",
      s!"t=1_000,v1={sig}", s!"t=+1000,v1={sig}", s!"t=1000, v1={sig}", s!"t=1000,v1={sig.toUpper}"].flatMap
    fun header => [1000, 1300, 1301].map fun now =>
      ⟨"verify", ({ payload := body, header, secret := "whsec_test", tolerance := 300, now } : Check).json.compress.toUTF8⟩

/-- The time of a header as Python's `int` reads it and ours does not: with a sign, blanks or
underscores, or of more than 18 digits. -/
def lenientTime (c : Check) : Bool :=
  (((c.header.splitOn ",").map item).find? (·.1 == "t")).any fun (_, value) =>
    value.any fun v => (Http.decimal? v).isNone && v.any Char.isDigit

def package : Package where
  name := "stripe"
  reference := .python "stripe"
  edges := edges
  case := case
  answer := answer
  shrinks := false
  recorded := 400
  known c reference :=
    if c.op != "verify" then none
    else (((String.fromUTF8? c.input).bind fun s => (Json.parse s).toOption).bind fun j =>
      (readCheck j).toOption).bind fun check =>
        if reference == some (.bool true) && !check.verified && lenientTime check then
          some "Python's int reads a time with a sign, blanks or underscores; ours reads 1 to 18 digits"
        else none

end Tests.Oracle.Stripe
