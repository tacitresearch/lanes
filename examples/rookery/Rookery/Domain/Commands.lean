import Rookery.Domain.Txns

/-! The commands the store runs (`Cmd`, `cmdHandler`) and everything rookery writes with (`writes`). -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-- What an account asks rookery to commit. -/
lanes_data inductive Op : Type → Type where
  | signUp (hash : String) (bot : Bool) : Op Unit
  | logIn (at_s : Int64) (checked : Checked) : Op LogInResult
  | logOut (at_s session : Int64) : Op Bool
  | newToken (at_s session : Int64) : Op (Option Int64)
  | web (at_s session : Int64) (action : Action) : Op (Option ActReply)
  | api (at_s token seq : Int64) (action : Action) : Op ActReply
  deriving CmdKind

structure Cmd (β : Type) where
  name : Name
  op : Op β

instance : CmdKind Cmd where
  cmdKind c := match c.op with
    | .web _ _ action => "web." ++ TagName.tagName action
    | .api _ _ _ action => "api." ++ TagName.tagName action
    | op => CmdKind.cmdKind op

def cmdHandler : CmdHandler RookeryDb RookeryError Cmd where
  run c :=
    let n := c.name.val
    match c.op with
    | .signUp hash bot => signUpTxn config n hash bot
    | .logIn at_s checked => logInTxn config at_s n checked
    | .logOut at_s session => logOutTxn config at_s n session
    | .newToken at_s session => newTokenTxn config at_s n session
    | .web at_s session action => webActTxn config at_s n session action
    | .api at_s token seq action => apiTxn config at_s n token seq action

/-- Everything rookery writes with: its commands, and no worker or prune task. -/
def writes : App.Writes RookeryDb RookeryError Cmd where
  commands := cmdHandler config

end Rookery
