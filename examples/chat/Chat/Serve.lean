import Chat.Store

/-! The room's fan-out over its feed in the store, and what the room's outputs that answer no
socket do: write a line, or start or stop handing a member the lines written. -/

namespace Chat.Serve

open Lanes Lanes.Db Std.Async

structure Wired where
  onOutput : Out → BaseIO Unit
  fanout : Fanout ReqId String

/-- `wait` says when the store may have written (`Database.written` in memory, `Postgres.Listen`);
`offer` gives the room an input from outside a request, and answers whether it was taken. -/
def wire (live : Live) (calls : Calls program) (wait : Nat → Async Bool)
    (offer : Request → BaseIO Bool) : IO Wired := do
  let read := Fanout.reads feed calls rfl (fun _ => rfl)
  let fanout ← IO.mkRef (none : Option (Fanout ReqId String))
  let delivery : Delivery ReqId String := {
    send := fun socket item => do
      -- A line the room did not take is not pulled for, so the member falls behind and is closed.
      if ← offer (.heard socket item.body) then
        if let some fo ← fanout.get then discard <| fo.pull socket
    close := fun socket => discard <| offer (.drop socket)
    resync := fun socket => discard <| offer (.drop socket) }
  let fo ← Fanout.start live.hub live.inbox_max read delivery wait live.wake_ms
  fanout.set (some fo)
  let later (x : Async Unit) : BaseIO Unit := discard <| (background x).block.toBaseIO
  let onOutput : Out → BaseIO Unit
    | .reply .. => pure ()
    | .publish line => later do discard <| calls.call (.inl line)
    | .follow socket => later do
      if let some (.head seq) ← read .head then discard <| fo.connect socket seq.toInt.toNat
    | .unfollow socket => discard <| fo.gone socket
  return { onOutput, fanout := fo }

end Chat.Serve
