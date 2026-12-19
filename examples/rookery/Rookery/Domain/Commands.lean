import Rookery.Domain.Txns

/-! # The commands the store runs (`Cmd`, `cmdHandler`), and everything rookery writes with
(`writes`) -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-- What an account asks rookery to commit, and what each answers. A time `at_s` is the
request's (`Txns`). -/
lanes_data inductive Op : Type → Type where
  | signUp (hash : PasswordHash) (kind : Kind) : Op SignUpReply
  | logIn (at_s : Int64) (visitor : Visitor) (checked : Checked) : Op LogInResult
  | logOut (at_s : Int64) (session : SessionId) : Op (Under Unit)
  | newToken (at_s : Int64) (session : SessionId) : Op (Under TokenReply)
  | web (at_s : Int64) (session : SessionId) (action : Action) : Op (Under ActReply)
  | api (at_s : Int64) (token : Generation) (seq : Seq) (action : Action) : Op ApiReply
  deriving CmdKind

/-- A command: the account it is made as, and what it asks. -/
structure Cmd (β : Type) where
  name : Name
  op : Op β

instance : CmdKind Cmd where
  cmdKind c := match c.op with
    | .web _ _ action => "web." ++ TagName.tagName action
    | .api _ _ _ action => "api." ++ TagName.tagName action
    | op => CmdKind.cmdKind op

/-- Each command as one transaction, made as its account. -/
def cmdHandler : CmdHandler RookeryDb RookeryError Cmd where
  run c :=
    let n := c.name
    match c.op with
    | .signUp hash kind => signUpTxn config n hash kind
    | .logIn at_s visitor checked => logInTxn config at_s n visitor checked
    | .logOut at_s session => logOutTxn config at_s n session
    | .newToken at_s session => newTokenTxn config at_s n session
    | .web at_s session action => webActTxn config at_s n session action
    | .api at_s token seq action => apiTxn config at_s n token seq action

/-- Everything rookery writes with: its commands, the prune of failed log-ins whose window has
run out (`pruneFailures`), and the prune of sessions begun `Config.session_s` ago, which have
ended (`Auth.Rows.Sessions.pruneTask`). -/
def writes : App.Writes RookeryDb RookeryError Cmd where
  commands := cmdHandler config
  prunes := [{ name := "prune.failures", retention_ms := config.lockout_s * 1000, run := pruneFailures },
    Auth.Rows.Sessions.pruneTask config.sessions RookeryDb.sessionsRef]

end Rookery
