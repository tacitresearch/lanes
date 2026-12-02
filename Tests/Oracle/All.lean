/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Base32
import Tests.Oracle.Base64
import Tests.Oracle.Cookie
import Tests.Oracle.Csv
import Tests.Oracle.Der
import Tests.Oracle.Html
import Tests.Oracle.Ip
import Tests.Oracle.Jose
import Tests.Oracle.Libpq
import Tests.Oracle.Json
import Tests.Oracle.MediaType
import Tests.Oracle.Metrics
import Tests.Oracle.Multipart
import Tests.Oracle.RateLimit
import Tests.Oracle.SigV4
import Tests.Oracle.Time
import Tests.Oracle.Url
import Tests.Oracle.WebSocket
import Tests.Oracle.Xml
import Tests.Redis.Resp
import Tests.Oracle.Run

/-! The packages compared with Go, and the replay of their recorded answers for `lake test`. -/

namespace Tests.Oracle

/-- The packages, in the groups `lanesOracle --shard` runs (`oracles/README.md`). -/
def shards : List (List Package) :=
  [[Jose.package, Json.package, WebSocket.package, RateLimit.package, Url.package],
    [Tests.Redis.Resp.package, Base64.package, Xml.package, Der.package, Cookie.package],
    [Metrics.package, Libpq.package, Multipart.package, MediaType.package, Time.package],
    [SigV4.package, Ip.package, Base32.package, Html.package, Csv.package]]

def packages : List Package := shards.flatten

def shardTests : List (String × Bool) :=
  let names := packages.map (·.name)
  let n := shards.length
  let shard (i : Nat) := (choose { command := "", shard := some (i, n) } shards).toOption
  let chosen := (List.range n).filterMap (shard ·.succ) |>.flatten |>.map (·.name)
  [("each oracle package is in one shard", names.eraseDups.length == names.length),
    ("--shard I/N for I from 1 to N runs every oracle package once", chosen == names),
    ("--shard refuses a shard 0, one past the last and a wrong count",
      (shard 0).isNone && (shard (n + 1)).isNone
        && (choose { command := "", shard := some (1, n + 1) } shards).toOption.isNone),
    ("--shard refuses a package of another shard",
      (choose { command := "", shard := some (2, n), names := [Jose.package.name] } shards).toOption.isNone)]

def unitTests : List (String × Bool) := Base32.tests ++ Base64.tests ++ Cookie.tests ++ Csv.tests ++ Html.tests ++ WebSocket.tests ++ Ip.tests ++ Jose.tests ++ MediaType.tests ++ RateLimit.tests ++ Time.tests ++ Url.tests ++ Der.tests ++ shardTests

def replayAll : IO (List (String × Bool)) :=
  return (← packages.mapM Package.replay).flatten

end Tests.Oracle
