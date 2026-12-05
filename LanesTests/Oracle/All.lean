/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Base32
import LanesTests.Oracle.Base64
import LanesTests.Oracle.Cookie
import LanesTests.Oracle.Csv
import LanesTests.Oracle.Der
import LanesTests.Oracle.Html
import LanesTests.Oracle.Ip
import LanesTests.Oracle.Jose
import LanesTests.Oracle.Libpq
import LanesTests.Oracle.Json
import LanesTests.Oracle.MediaType
import LanesTests.Oracle.Metrics
import LanesTests.Oracle.Multipart
import LanesTests.Oracle.RateLimit
import LanesTests.Oracle.SigV4
import LanesTests.Oracle.Time
import LanesTests.Oracle.Url
import LanesTests.Oracle.WebSocket
import LanesTests.Oracle.Xml
import LanesTests.Redis.Resp
import LanesTests.Oracle.Run

/-! The packages compared with Go, and the replay of their recorded answers for `lake test`. -/

namespace LanesTests.Oracle

/-- The packages, in the groups `lanesOracle --shard` runs (`oracles/README.md`). -/
def shards : List (List Package) :=
  [[Jose.package, Json.package, WebSocket.package, RateLimit.package, Url.package],
    [LanesTests.Redis.Resp.package, Base64.package, Xml.package, Der.package, Cookie.package],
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

end LanesTests.Oracle
