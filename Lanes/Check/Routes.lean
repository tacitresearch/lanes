/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Program
public import Lanes.Web.Http.Router.Effect

/-! The one lowering of route effects into a pure `Db.Program`, for checks and proofs. -/

@[expose] public section

namespace Lanes.Http.Effect

open Lanes.Http Lanes.Db

universe u v

namespace RouteEff

/-- Lower a `RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)` to a pure `Db.Program S E OQ OA R`.
Shared by `Check.Service.Routes` and pure verification harnesses so there is one canonical
lowering of route effects into `Db.Program`. -/
def lower {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {S : Type} [Tables S] {E OQ OA R : Type}
    (toQuery : ∀ {β : Type}, Q β → QueryM S E β)
    (toTxn : ∀ {β : Type}, Cmd β → TxnM S E β)
    (toExt : ∀ {β : Type}, Ext β → β)
    (hash : String → String) (verify : String → String → Bool)
    (random : Nat → ByteArray)
    (toHttp : OutboundHttpReq → Option (OQ × Nat))
    (ofReply : Rpc.Reply OA → Except String OutboundHttpResp)
    (mint : String → Version → List Span → LiveToken)
    (streamMaxChunks : Nat)
    (observe : Response → R) :
    RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) → Db.Program S E OQ OA R
  | .pure (.response resp) => .done (observe resp)
  | .pure (.stream status headers chunks) =>
    .done (observe { status, headers, body := chunks.foldl (· ++ ·) ByteArray.empty })
  | .pure (.streamPull status headers src) =>
    .done (observe { status, headers, body := src.drain toExt streamMaxChunks })
  | .pure (.ws handler post) =>
    .query (toQuery handler.onConnect) fun o =>
      match wsConnectOutcome post o with
      | .ok _ => .done (observe (wsAcceptResponse handler post))
      | .error resp => .done (observe resp)
  | .query q k => .query (toQuery q) fun o =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k o)
  | .liveQuery q topic k =>
    .watch (toQuery q) fun o =>
      let (res, tok?) : Db.Outcome E _ × Option LiveToken := match o with
        | .ok (a, v, spans) => (.ok a, some (mint topic v spans))
        | .aborted e => (.aborted e, none)
        | .failed why => (.failed why, none)
        | .unknown why => (.unknown why, none)
      let observe' := match tok? with
        | some tok => fun resp => observe (tok.applyHeaders resp)
        | none => observe
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe' (k res tok?)
  | .txn c k => .txn (toTxn c) fun o =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k o)
  | .offload (.hashPassword pw) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (hash pw))
  | .offload (.verifyPassword pw stored) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (verify pw stored))
  | .offload (.randomBytes n) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (random n))
  | .offload (.httpCall req) k =>
      match toHttp req with
      | some (outReq, deadline_ms) =>
        .call outReq deadline_ms fun reply =>
          lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (ofReply reply))
      | none =>
        lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe
          (k (.error "no outbound http in this model"))
  | .offload (.ext op) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (toExt op))

end RouteEff

end Lanes.Http.Effect
