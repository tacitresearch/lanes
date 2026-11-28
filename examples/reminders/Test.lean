import Reminders.Check
import Reminders.Serve
import Lanes.Testing

/-!
`lake test`: the model checks of `Reminders.Check`, then, when `LANES_POSTGRES=host:port` names
a PostgreSQL (`scripts/postgres-test-server`), the application over HTTP on it. A local
notification service answers `503` to the first two deliveries of a reminder and takes the
third; the reminder is sent with the same `Idempotency-Key` each time. A reminder due in an
hour waits, and is cancelled. Then the server is stopped and started again on the same
database: what was sent stays sent, nothing is delivered again, and the cancelled reminder stays
cancelled.
-/

open Std Std.Async Lanes Lanes.Http Reminders

/-- A service that answers `503` to the first two deliveries under a key and takes the third,
and tells how many deliveries a key had (`GET /count?key=`). -/
abbrev notifySig := Server.sig (ReqId × Request) (ReqId × Response)

def notify : Service (ReqId × Request) (ReqId × Response) (List (String × Nat)) where
  init := []
  step := fun seen (id, request) =>
    match request.method with
    | .get =>
      let key := (request.query.lookup "key").getD ""
      (seen, [(id, .text s!"{(seen.lookup key).getD 0}")])
    | _ =>
      let key := (request.header? "idempotency-key").getD ""
      let n := (seen.lookup key).getD 0 + 1
      ((key, n) :: seen.filter (·.1 != key), [(id, if n ≤ 2 then .text "busy" 503 else .text "taken")])

def notifyBridge : Bridge notifySig where
  decode id request := .ok (id, request)
  encode := some

def deliveries (port : UInt16) (key : String) : Async Nat := do
  let r ← Client.exchange
    { host := "127.0.0.1", port, request := { method := .get, path := ["count"], query := [("key", key)] } } {}
  return ((Testing.text r).toNat?).getD 0

/-- Whether `ready` holds within `patience_ms`, asked every `every_ms`. -/
def waitFor (patience_ms : Nat) (ready : Async Bool) (every_ms : Nat := 50) : Async Bool := do
  let stop_ms := (← IO.monoMsNow) + patience_ms
  while (← IO.monoMsNow) < stop_ms do
    if ← ready then return true
    Async.sleep (.ofNat every_ms)
  ready

/-- Whether the browser's page shows `text` within eight seconds. -/
def shown (b : Testing.Browser) (text : String) : Async Bool :=
  waitFor 8000 do return Testing.shows (← b.get []) text

def deployment (postgres : Postgres.Client.Config) (notifyPort : UInt16)
    (migrations : List (String × String)) : Serve.Deployment :=
  { config := { jobs := { attempts_max := 4, lease_ms := 3000, backoff_ms := 50, backoff_max_ms := 200 } }
    server := { port := 0 }
    postgres
    notify := { host := "127.0.0.1", port := notifyPort, request := { method := .post, path := ["notify"] } }
    attempt_ms := 1000, poll_ms := 50, migrations }

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return [("reminders on postgres: skipped, LANES_POSTGRES is not set", true)]
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := portText.toNat!.toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let migrations ← Postgres.Typed.readMigrations "migrations"
  let errors ← (Postgres.Typed.reset pg schema (migrations.map (·.1))).block
  unless errors.isEmpty do return [(s!"reminders on postgres: the table is dropped: {errors}", false)]
  Lanes.block do
    let service ← serve (Server.system notify) notifyBridge { port := 0 }
    let some notifyPort := service.port | return [("the notification service reports its port", false)]
    let d := deployment pg notifyPort migrations
    let first ← Serve.start d
    let some port := first.server.port | return [("the server reports its port", false)]
    let b ← Testing.Browser.new port
    discard <| b.post ["remind"] [("text", "tea"), ("in", "0")]
    let sent ← shown b "tea (sent)"
    discard <| b.post ["remind"] [("text", "later"), ("in", "3600")]
    let waiting ← shown b "later (waiting)"
    discard <| b.post ["cancel", "1"]
    let cancelled ← shown b "later (cancelled)"
    first.stop
    let again ← Serve.start d
    let some port := again.server.port | return [("the server reports its port again", false)]
    let restarted ← (b.at port).get []
    -- Time for a delivery that must not happen.
    Async.sleep 300
    again.stop
    let tries ← deliveries notifyPort "reminder-0"
    service.stop
    return [
      ("reminders: a reminder the service refuses twice is sent on its third attempt, under one key",
        sent && tries == 3),
      ("reminders: a reminder due later waits", waiting),
      ("reminders: a reminder that waits is cancelled", cancelled),
      ("reminders: after a restart the reminders are as they were, and none is delivered again",
        Testing.shows restarted "tea (sent)" && Testing.shows restarted "later (cancelled)" && tries == 3) ]

def main (args : List String) : IO UInt32 := do
  let delivered := Check.delivered
  let cancelled := Check.cancelled
  let checks := [
    Lanes.Testing.Result.check
      "reminders: checked beside the store's model and a service that refuses, answers unknown or never"
      delivered delivered.renderSystem,
    Lanes.Testing.Result.check "reminders: a reminder cancelled, and the bound on those that wait"
      cancelled cancelled.renderSystem ]
  Lanes.Testing.report args (checks ++ Lanes.Testing.Result.tests (← live))
