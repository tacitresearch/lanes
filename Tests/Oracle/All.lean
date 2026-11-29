/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
import Tests.Oracle.Url
import Tests.Oracle.Utf16
import Tests.Oracle.Varint
import Tests.Oracle.WebSocket
import Tests.Oracle.Xml
import Tests.Aws.Mail
import Tests.Aws.CloudFront

/-! The packages compared with Go, and the replay of their recorded answers for `lake test`. -/

namespace Tests.Oracle

def packages : List Package :=
  [Base32.package, Base64.package, Cbor.package, Ip.package, Time.package, Json.package,
    MediaType.package, FileType.package,
    RateLimit.package, Url.package, Xml.package, Metrics.package, SigV4.package, Jose.package,
    Libpq.package,
    Checks.Mail.package, NameAddr.package, NameAddr.Forms.package, Checks.CloudFront.package, Csv.package, Path.package, Html.package,
    WebSocket.package, Multipart.package, Compress.package, Message.package, Cookie.package,
    Sniff.package, CaseFold.package, GeneralCategory.package, Normalize.package, Utf16.package, Varint.package, QuotedPrintable.package,
    Pem.package, Stripe.package, Float.package, Der.package, Precis.points, Precis.rules, Precis.profile]

def unitTests : List (String × Bool) := Base32.tests ++ Base64.tests ++ Cookie.tests ++ Csv.tests ++ Path.tests ++ Html.tests ++ WebSocket.tests ++ Ip.tests ++ Jose.tests ++ MediaType.tests ++ FileType.tests ++ RateLimit.tests ++ Sniff.tests ++ CaseFold.tests ++ GeneralCategory.tests ++ Normalize.tests ++ Time.tests ++ Url.tests ++ Utf16.tests ++ Varint.tests ++ QuotedPrintable.tests ++ Pem.tests ++ Float.tests ++ NameAddr.tests ++ NameAddr.knownTests ++ Der.tests ++ Precis.tests

def replayAll : IO (List (String × Bool)) :=
  return (← packages.mapM Package.replay).flatten ++ (← Precis.limitTests)

end Tests.Oracle
