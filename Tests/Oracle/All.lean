/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Anthropic
import Tests.Oracle.Base32
import Tests.Oracle.Base64
import Tests.Oracle.CaseFold
import Tests.Oracle.GeneralCategory
import Tests.Oracle.Cbor
import Tests.Oracle.Compress
import Tests.Oracle.Cookie
import Tests.Oracle.Csv
import Tests.Oracle.Der
import Tests.Oracle.FileType
import Tests.Oracle.Float
import Tests.Oracle.Html
import Tests.Oracle.Ip
import Tests.Oracle.Jose
import Tests.Oracle.Libpq
import Tests.Oracle.Json
import Tests.Oracle.MediaType
import Tests.Oracle.Message
import Tests.Oracle.Path
import Tests.Oracle.Pem
import Tests.Oracle.Precis
import Tests.Oracle.QuotedPrintable
import Tests.Oracle.Metrics
import Tests.Oracle.Multipart
import Tests.Oracle.NameAddr
import Tests.Oracle.Normalize
import Tests.Oracle.RateLimit
import Tests.Oracle.SigV4
import Tests.Oracle.Sniff
import Tests.Oracle.Stripe
import Tests.Oracle.Time
import Tests.Oracle.Otlp
import Tests.Oracle.TraceContext
import Tests.Oracle.Url
import Tests.Oracle.Utf16
import Tests.Oracle.Varint
import Tests.Oracle.WebSocket
import Tests.Oracle.Xml
import Tests.Aws.Mail
import Tests.Aws.CloudFront
import Tests.Redis.Resp
import Tests.Oracle.Run

/-! The packages compared with Go, and the replay of their recorded answers for `lake test`. -/

namespace Tests.Oracle

/-- The packages, in the groups `lanesOracle --shard` runs (`oracles/README.md`). -/
def shards : List (List Package) :=
  [[Jose.package, Json.package, WebSocket.package, Cbor.package, RateLimit.package, Url.package,
      Base64.package, Xml.package, Utf16.package],
    [Message.package, Precis.points, Tests.Redis.Resp.package, TraceContext.package, Anthropic.package, Otlp.package],
    [Metrics.package, Checks.CloudFront.package, Libpq.package, Float.package, Multipart.package,
      GeneralCategory.package, MediaType.package, Sniff.package, Time.package, Ip.package],
    [SigV4.package, Compress.package, Stripe.package, NameAddr.Forms.package, Der.package, Cookie.package,
      NameAddr.package, QuotedPrintable.package, Pem.package, Base32.package, Precis.rules,
      FileType.package, Html.package, Precis.profile, Normalize.package, Varint.package,
      Checks.Mail.package, Csv.package, CaseFold.package, Path.package]]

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

def unitTests : List (String × Bool) := Base32.tests ++ Base64.tests ++ Cookie.tests ++ Csv.tests ++ Path.tests ++ Html.tests ++ WebSocket.tests ++ Ip.tests ++ Jose.tests ++ MediaType.tests ++ FileType.tests ++ RateLimit.tests ++ Sniff.tests ++ CaseFold.tests ++ GeneralCategory.tests ++ Normalize.tests ++ Time.tests ++ Url.tests ++ Utf16.tests ++ Varint.tests ++ QuotedPrintable.tests ++ Pem.tests ++ Float.tests ++ NameAddr.tests ++ NameAddr.knownTests ++ Der.tests ++ Precis.tests ++ TraceContext.tests ++ Otlp.tests ++ shardTests

def replayAll : IO (List (String × Bool)) :=
  return (← packages.mapM Package.replay).flatten ++ (← Precis.limitTests)

end Tests.Oracle
