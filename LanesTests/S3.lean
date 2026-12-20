/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Model
import Lanes.Outside.ObjectStore
import Lanes.Testing
import Lanes.Services.S3
import Lanes.Services.S3.Model
import Lanes.Services.S3.Testing
import LanesTests.Tls

/-!
The S3 client: the XML reader on ListObjectsV2 and error documents as S3 writes them, and on
what it must refuse; the calls built for each operation and each way of naming a bucket; what a
response means; the model of an object store; and the client against the test kit's fake S3
(`Lanes/Services/S3/Testing.lean`), over plain HTTP, which checks each signature as S3 would. A system
calling the fake through `S3.call` is checked against the model. Nothing here calls AWS.
-/

namespace LanesTests.S3

open Lanes Lanes.S3 Lanes.Http Std Std.Async

def bytes (s : String) : ByteArray := s.toUTF8

/-! ## The XML reader -/

def listing : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
    ++ "<ListBucketResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">"
    ++ "<Name>examplebucket</Name><Prefix>photos%2F</Prefix><KeyCount>2</KeyCount>"
    ++ "<MaxKeys>2</MaxKeys><Delimiter>%2F</Delimiter><EncodingType>url</EncodingType>"
    ++ "<IsTruncated>true</IsTruncated>\n  <Contents>\n    <Key>photos%2F2006%2Fa+b.jpg</Key>\n"
    ++ "    <LastModified>2009-10-12T17:50:30.000Z</LastModified>\n"
    ++ "    <ETag>&quot;fba9dede5f27731c9771645a39863328&quot;</ETag>\n"
    ++ "    <Size>434234</Size>\n    <StorageClass>STANDARD</StorageClass>\n  </Contents>\n"
    ++ "  <Contents><Key>photos%2F%E1%88%B4%2B1</Key><LastModified>2009-10-12T17:50:31.000Z"
    ++ "</LastModified><ETag>\"x\"</ETag><Size>0</Size><Owner><ID>1</ID></Owner></Contents>"
    ++ "<CommonPrefixes><Prefix>photos%2F2007%2F</Prefix></CommonPrefixes>"
    ++ "<!-- a comment --><NextContinuationToken>1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM="
    ++ "</NextContinuationToken></ListBucketResult>\n"

def errorDocument : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<Error><Code>NoSuchKey</Code><Message>The "
    ++ "resource you requested does not exist</Message><Resource>/mybucket/myfoto.jpg</Resource>"
    ++ "<RequestId>4442587FB7D0A2F9</RequestId></Error>"

def deep (n : Nat) : String :=
  String.join (List.replicate n "<a>") ++ String.join (List.replicate n "</a>")

def expectedPage : Page where
  entries := [
    { key := "photos/2006/a b.jpg", size := 434234, etag := "\"fba9dede5f27731c9771645a39863328\"",
      lastModified := "2009-10-12T17:50:30.000Z" },
    { key := "photos/ሴ+1", size := 0, etag := "\"x\"", lastModified := "2009-10-12T17:50:31.000Z" }]
  prefixes := ["photos/2007/"]
  next := some "1ueGcxLPRx1Tr/XYExHnhbYLgveDs2J/wm36Hy4vbOwM="

def xmlTests : List (String × Bool) :=
  let page := page? (bytes listing)
  [ ("s3 xml: a ListObjectsV2 page, its keys unescaped, a + as a space", page == some expectedPage),
    ("s3 xml: a page not truncated has no next, and an empty one no entries",
      page? (bytes "<ListBucketResult><IsTruncated>false</IsTruncated><NextContinuationToken>t\
        </NextContinuationToken><Prefix/></ListBucketResult>")
        == some { entries := [] }),
    ("s3 xml: an error's code", errorCode (bytes errorDocument) == "NoSuchKey"
      && errorCode (bytes "not xml") == "" && errorCode (bytes listing) == ""),
    ("s3 xml: references, decimal and hex, and attributes in either quote",
      ((Xml.parse "<a x='1>' y=\"&\">&lt;&#65;&#x42;&amp;&apos;</a>").map (·.content))
        == some "<AB&'"),
    ("s3 xml: an element's children by name, its first, and the text of that",
      match Xml.parse "<r><a>1</a><b>x</b><a>2</a></r>" with
      | some root => (root.all "a").map (·.content) == ["1", "2"]
          && (root.child? "b").map (·.content) == some "x" && root.text? "a" == some "1"
          && root.text? "c" == none
      | none => false),
    ("s3 xml: a text of a million characters, or of references, is read without running out of stack",
      let long := String.ofList (List.replicate 1000000 'x')
      ((Xml.parse ("<a>" ++ long ++ "</a>")).map (·.content.length)) == some 1000000
        && ((Xml.parse ("<a>" ++ String.join (List.replicate 200000 "&amp;") ++ "</a>")).map
          (·.content.length)) == some 200000
        && (Xml.parse ("<a>" ++ String.ofList (List.replicate 100000 '&') ++ "</a>")).isNone
        && (Xml.parse "<a>&ampxxxxxxxxx;</a>").isNone),
    ("s3 xml: escape reads back",((Xml.parse ("<a>" ++ Xml.escape "<&>\"'é" ++ "</a>")).map
      (·.content)) == some "<&>\"'é"),
    ("s3 xml: a document type, CDATA and an unknown entity are refused",
      (Xml.parse "<!DOCTYPE a [<!ENTITY e \"x\">]><a>&e;</a>").isNone
        && (Xml.parse "<a><![CDATA[x]]></a>").isNone && (Xml.parse "<a>&e;</a>").isNone
        && (Xml.parse "<a>&#0;</a>").isNone && (Xml.parse "<a>&#xD800;</a>").isNone),
    ("s3 xml: an end tag that does not match, one missing, two roots, text outside are refused",
      (Xml.parse "<a></b>").isNone && (Xml.parse "<a>").isNone && (Xml.parse "<a/><b/>").isNone
        && (Xml.parse "x<a/>").isNone && (Xml.parse "").isNone && (Xml.parse "<a>x<b></a>").isNone),
    ("s3 xml: nesting is bounded", (Xml.parse (deep 16)).isSome && (Xml.parse (deep 17)).isNone),
    ("s3 xml: what is not a page is not read as one",
      page? (bytes errorDocument) == none
        && page? (bytes "<ListBucketResult><Contents><Key>a</Key></Contents></ListBucketResult>")
          == none
        && page? (bytes "<ListBucketResult><Contents><Key>%zz</Key><Size>1</Size></Contents>\
          </ListBucketResult>") == none),
    ("s3 xml: repeated comments and processing instructions parse linearly and refuse malformed comments",
      let many := String.join (List.replicate 1000 "<!--c--><?pi x?>")
      ((Xml.parse ("<a>" ++ many ++ "ok</a>")).map (·.content)) == some "ok"
        && (Xml.parse "<a><!--a--b--></a>").isNone
        && (Xml.parse "<a><!--a---></a>").isNone
        && (Xml.parse "<a><!--unterminated</a>").isNone
        && (Xml.parse "<a><?unterminated</a>").isNone),
    ("s3 xml: every cut of a page is read or refused, never more",
      let chars := listing.toList
      (List.range chars.length).all fun n =>
        let cut := String.ofList (chars.take n)
        (Xml.parse cut).isNone || (page? (bytes cut)).isSome) ]

/-! ## Calls -/

def creds : SigV4.Credentials :=
  { accessKeyId := "AKIAIOSFODNN7EXAMPLE",
    secretAccessKey := ⟨"wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY"⟩ }

def docTime : Civil.DateTime := Civil.DateTime.ofUnix 1369353600

def key (s : String) : Key := (Key.of? s).getD ⟨"k", by decide⟩

def aws : Bucket := { name := "examplebucket", region := "us-east-1", endpoint := Endpoint.aws "us-east-1" }

def minio : Bucket :=
  { name := "videos", region := "us-east-1",
    endpoint := { host := "localhost", port := 9000, scheme := .http, addressing := .path } }

def callTests : List (String × Bool) :=
  let get := call aws creds docTime (.get (key "test.txt") (some (.span 0 9 (by decide))))
  let put := call minio creds docTime (.put (key "a b/c.mp4") (bytes "x") (some "video/mp4"))
  let head := call minio creds docTime (.head (key "a"))
  let list := call minio creds docTime (.list "a/" (some "/") (some "t") ⟨2, by decide⟩)
  let unsigned := call minio creds docTime (.put (key "k") (bytes "x")) .unsigned
  [ ("s3 call: virtual-hosted, over https, the range and the payload signed",
      get.host == "examplebucket.s3.us-east-1.amazonaws.com" && get.port == 443
        && get.scheme == .https && get.authority == get.host && get.request.target == "/test.txt"
        && get.request.headers.lookup "range" == some "bytes=0-9"
        && get.request.headers.lookup "x-amz-date" == some "20130524T000000Z"
        && (get.request.headers.lookup "authorization").any
          (·.startsWith ("AWS4-HMAC-SHA256 Credential=AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/"
            ++ "aws4_request, SignedHeaders=host;range;x-amz-content-sha256;x-amz-date, ")) ),
    ("s3 call: path-style, over http on a port of its own, which the Host names",
      put.host == "localhost" && put.authority == "localhost:9000" && put.scheme == .http
        && put.request.target == "/videos/a%20b/c.mp4" && put.request.method == .put
        && put.request.headers.lookup "content-type" == some "video/mp4"
        && put.request.headers.lookup "x-amz-content-sha256" == some (SigV4.payloadHash (bytes "x"))),
    ("s3 call: a head goes as HEAD, a listing with its parameters in canonical order",
      head.headOnly && !put.headOnly && (head.request.wireHead head.authority).any
          (fun w => (String.fromUTF8? w).any (·.startsWith "HEAD /videos/a HTTP/1.1\r\n"))
        && list.request.target == "/videos?continuation-token=t&delimiter=%2F&encoding-type=url"
          ++ "&list-type=2&max-keys=2&prefix=a%2F"),
    ("s3 call: a body sent unsigned says so",
      unsigned.request.headers.lookup "x-amz-content-sha256" == some "UNSIGNED-PAYLOAD"),
    ("s3 call: a session token is sent and signed",
      let c := call minio { creds with sessionToken := some ⟨"tok"⟩ } docTime (.delete (key "a"))
      c.request.headers.lookup "x-amz-security-token" == some "tok"
        && (c.request.headers.lookup "authorization").any fun a =>
          (a.splitOn "x-amz-security-token").length == 2),
    ("s3 presign: AWS's example, as a link",
      presign aws creds docTime .get (key "test.txt") ⟨86400, by decide⟩
        == "https://examplebucket.s3.us-east-1.amazonaws.com/test.txt?X-Amz-Algorithm=AWS4-HMAC-"
          ++ "SHA256&X-Amz-Credential=AKIAIOSFODNN7EXAMPLE%2F20130524%2Fus-east-1%2Fs3%2Faws4_"
          ++ "request&X-Amz-Date=20130524T000000Z&X-Amz-Expires=86400&X-Amz-SignedHeaders=host&X-"
          ++ "Amz-Signature=" ++ (SigV4.presign creds docTime ⟨"us-east-1", "s3"⟩
            "examplebucket.s3.us-east-1.amazonaws.com" "GET" ["test.txt"] [] ⟨86400, by decide⟩
            |>.getLast!.2)),
    ("s3 presign: AWS's example link, to the byte",
      presign { aws with endpoint := { host := "s3.amazonaws.com" } } creds docTime .get
          (key "test.txt") ⟨86400, by decide⟩
        == "https://examplebucket.s3.amazonaws.com/test.txt?X-Amz-Algorithm=AWS4-HMAC-SHA256"
          ++ "&X-Amz-Credential=AKIAIOSFODNN7EXAMPLE%2F20130524%2Fus-east-1%2Fs3%2Faws4_request"
          ++ "&X-Amz-Date=20130524T000000Z&X-Amz-Expires=86400&X-Amz-SignedHeaders=host"
          ++ "&X-Amz-Signature=aeeed9bbccd4d02ee5c0109b86d86835f995330da4c265957d157751f604d404"),
    ("s3 presign: a put whose content type is signed, path-style with a port",
      (presign minio creds docTime .put (key "x/y z") ⟨60, by decide⟩ (some "image/png")).startsWith
        "http://localhost:9000/videos/x/y%20z?X-Amz-Algorithm=AWS4-HMAC-SHA256&"
        && ((presign minio creds docTime .put (key "x") ⟨60, by decide⟩ (some "image/png")).splitOn
          "X-Amz-SignedHeaders=content-type%3Bhost").length == 2),
    ("s3 key: one to 1024 bytes", (Key.of? "").isNone && (Key.of? "a").isSome
      && (Key.of? (String.ofList (List.replicate 1024 'k'))).isSome
      && (Key.of? (String.ofList (List.replicate 1025 'k'))).isNone) ]

def interpretTests : List (String × Bool) :=
  let k := key "a"
  let r (status : Nat) (headers : List (String × String) := []) (body := "") : Response :=
    { status, headers, body := bytes body }
  [ ("s3 answer: stored, with its tag", interpret (.put k .empty) (r 200 [("etag", "\"e\"")])
      == .stored (some "\"e\"")),
    ("s3 answer: an object, whole or a range",
      interpret (.get k) (r 200 [("content-type", "text/plain")] "hello")
          == .object { size := 5, contentType := some "text/plain" } (bytes "hello")
        && interpret (.get k (some (.starting 1))) (r 206 [("Content-Range", "bytes 1-4/5")] "ello")
          == .object { size := 4 } (bytes "ello")),
    ("s3 answer: a 206 is an object only when it is the range asked for, whole",
      interpret (.get k (some (.starting 1))) (r 206 [] "ello") == .unreadable
        && interpret (.get k (some (.span 0 9 (by decide)))) (r 206 [("content-range", "bytes 0-1/50")] "he")
          == .unreadable
        && interpret (.get k (some (.span 0 9 (by decide)))) (r 206 [("content-range", "bytes 0-4/5")] "hel")
          == .unreadable
        && interpret (.get k (some (.span 0 9 (by decide)))) (r 206 [("content-range", "bytes 0-4/5")] "hello")
          == .object { size := 5 } (bytes "hello")
        && interpret (.get k) (r 206 [("content-range", "bytes 0-4/5")] "hello") == .unreadable),
    ("s3 answer: a 416 is the empty object only when it says the object holds no bytes, and nothing else",
      let span := some (Range.span 0 9 (by decide))
      let invalid (size : String) :=
        s!"<Error><Code>InvalidRange</Code><ActualObjectSize>{size}</ActualObjectSize></Error>"
      let sized (sizes : List String) :=
        "<Error><Code>InvalidRange</Code>"
          ++ String.join (sizes.map fun n => s!"<ActualObjectSize>{n}</ActualObjectSize>") ++ "</Error>"
      interpret (.get k span) (r 416 [] (invalid "0")) == .object { size := 0 } .empty
        && interpret (.get k span) (r 416 [("content-range", "bytes */0")]) == .object { size := 0 } .empty
        && interpret (.get k span) (r 416 [("Content-Range", "bytes */0")] (invalid "0"))
          == .object { size := 0 } .empty
        && interpret (.get k span) (r 416 [] (invalid "5")) == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [("content-range", "bytes */5")]) == .refused 416 ""
        && interpret (.get k span) (r 416 [("content-range", "bytes */42")] (invalid "0"))
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [("content-range", "bytes */0")] (invalid "42"))
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [("content-range", "bytes */0")] (invalid "many"))
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [("content-range", "bytes */0"), ("content-range", "bytes */0")])
          == .refused 416 ""
        && interpret (.get k span) (r 416 [("content-range", "bytes */0"), ("content-range", "bytes */9")] (invalid "0"))
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [] (sized ["0", "42"])) == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [] (sized ["42", "0"])) == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [("content-range", "bytes */0")] (sized ["0", "42"]))
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [] (sized ["0", "0"])) == .object { size := 0 } .empty
        && interpret (.get k span)
            (r 416 [] "<Error><Code>InvalidRange</Code><Code>AccessDenied</Code><ActualObjectSize>0</ActualObjectSize></Error>")
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416 [] "<Error><Code>InvalidRange</Code></Error>")
          == .refused 416 "InvalidRange"
        && interpret (.get k span) (r 416) == .refused 416 ""
        && interpret (.get k span) (r 416 [] "<Error><Code>AccessDenied</Code><ActualObjectSize>0</ActualObjectSize></Error>")
          == .refused 416 "AccessDenied"
        && interpret (.get k) (r 416 [] (invalid "0")) == .refused 416 "InvalidRange"),
    ("s3 answer: a head's size is its Content-Length",
      interpret (.head k) (r 200 [("content-length", "12")]) == .found { size := 12 }
        && interpret (.head k) (r 200) == .unreadable),
    ("s3 answer: missing, deleted, and refused with S3's code",
      interpret (.get k) (r 404 [] errorDocument) == .missing && interpret (.head k) (r 404) == .missing
        && interpret (.delete k) (r 204) == .deleted
        && interpret (.put k .empty) (r 403 [] "<Error><Code>AccessDenied</Code></Error>")
          == .refused 403 "AccessDenied"
        && interpret (.list) (r 404 [] "<Error><Code>NoSuchBucket</Code></Error>")
          == .refused 404 "NoSuchBucket"),
    ("s3 answer: a get of a bucket that is gone is refused, not missing",
      interpret (.get k) (r 404 [] "<Error><Code>NoSuchBucket</Code></Error>")
          == .refused 404 "NoSuchBucket"
        && interpret (.get k) (r 404) == .missing
        && interpret (.get k) (r 403 [] "<Error><Code>AccessDenied</Code></Error>")
          == .refused 403 "AccessDenied"),
    ("s3 answer: each multipart call, answered and refused",
      interpret (.uploadPart k "u" ⟨1, by decide⟩ .empty) (r 200 [("etag", "\"e\"")]) == .stored (some "\"e\"")
        && interpret (.uploadPart k "u" ⟨1, by decide⟩ .empty) (r 404 [] "<Error><Code>NoSuchUpload</Code></Error>")
          == .refused 404 "NoSuchUpload"
        && interpret (.createUpload k) (r 200 [] "<InitiateMultipartUploadResult><UploadId>u</UploadId></InitiateMultipartUploadResult>")
          == .started "u"
        && interpret (.createUpload k) (r 200 [] "<x/>") == .unreadable
        && interpret (.abortUpload k "u") (r 204) == .deleted
        && interpret (.abortUpload k "u") (r 404 [] "<Error><Code>NoSuchUpload</Code></Error>")
          == .refused 404 "NoSuchUpload"
        && interpret (.listParts k "u") (r 403 [] "<Error><Code>AccessDenied</Code></Error>")
          == .refused 403 "AccessDenied"),
    ("s3 answer: a head's checksum is its x-amz-checksum-sha256",
      interpret (.head k true) (r 200 [("content-length", "3"), ("x-amz-checksum-sha256", "c-2")])
          == .found { size := 3, checksum := some "c-2" }),
    ("s3 multipart: checksums are asked for, sent with each part and listed in the Complete only when given; a head asks for one only when told",
      let one : PartNumber := ⟨1, by decide⟩
      let two : PartNumber := ⟨2, by decide⟩
      match Manifest.of? [(one, "\"a\""), (two, "\"b\"")] with
      | none => false
      | some m =>
        (Op.createUpload k none true).headers.contains ("x-amz-checksum-algorithm", "SHA256")
          && !(Op.createUpload k).headers.any (·.1 == "x-amz-checksum-algorithm")
          && (Op.uploadPart k "u" one .empty (some "c1")).headers.contains ("x-amz-checksum-sha256", "c1")
          && (Op.uploadPart k "u" one .empty).headers.isEmpty
          && (Op.head k true).headers.contains ("x-amz-checksum-mode", "ENABLED")
          && (Op.head k).headers.isEmpty
          && m.xml ["c1", "c2"] == "<CompleteMultipartUpload xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\"><Part><PartNumber>1</PartNumber><ETag>&quot;a&quot;</ETag><ChecksumSHA256>c1</ChecksumSHA256></Part><Part><PartNumber>2</PartNumber><ETag>&quot;b&quot;</ETag><ChecksumSHA256>c2</ChecksumSHA256></Part></CompleteMultipartUpload>"
          && !(m.xml).contains "Checksum"),
    ("s3 answer: a listing, or what cannot be one",
      interpret .list (r 200 [] listing) == .listed expectedPage
        && interpret .list (r 200 [] "<x/>") == .unreadable) ]

/-! ## The model of an object store -/

/-- A caller of the store: asked, it calls with a deadline of `deadline_ms`; told, it reports. -/
inductive In where
  | ask (id : Nat) (op : Op)
  | reply (id : Nat) (answer : Rpc.Reply Answer)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | call (c : Rpc.Call Op)
  | done (id : Nat) (answer : Rpc.Reply Answer)
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Out ⊕ In

/-- The store's model sees the calls and answers it has a request and an answer for. -/
def toStep : TraceItem → Option (Rpc.Step (Outside.ObjectStore.Request String ByteArray)
    (Outside.ObjectStore.Answer ByteArray) Empty)
  | .inl (.call c) => c.request.modelled.map fun r => .call ⟨c.id, c.deadline_ms, r⟩
  | .inr (.reply id .unknown) => some (.reply id .unknown)
  | .inr (.reply id (.answer a)) => a.modelled.map fun a => .reply id (.answer a)
  | _ => none

def run (events : List TraceItem) : Bool := Outside.ObjectStore.server.allows (events.filterMap toStep)

def out (c : Nat) (op : Op) : TraceItem := .inl (.call ⟨c, 3000, op⟩)

def answered (c : Nat) (a : Answer) : TraceItem := .inr (.reply c (.answer a))

def timedOut (c : Nat) : TraceItem := .inr (.reply c .unknown)

def obj (body : String) : Answer := .object { size := body.length } (bytes body)

def modelTests : List (String × Bool) :=
  let k := key "k"
  let put (c : Nat) (v : String) := out c (.put k (bytes v))
  [ ("object store: a get sees the last write answered",
      run [put 0 "a", answered 0 (.stored none), out 1 (.get k), answered 1 (obj "a")]
        && !run [put 0 "a", answered 0 (.stored none), out 1 (.get k), answered 1 (obj "b")]
        && !run [put 0 "a", answered 0 (.stored none), out 1 (.get k), answered 1 .missing]),
    ("object store: nothing is read that was not put",
      run [out 0 (.get k), answered 0 .missing] && !run [out 0 (.get k), answered 0 (obj "a")]),
    ("object store: a write that timed out may have taken effect, or not, or later",
      let timed := [put 0 "a", timedOut 0]
      run (timed ++ [out 1 (.get k), answered 1 (obj "a")])
        && run (timed ++ [out 1 (.get k), answered 1 .missing])
        && run (timed ++ [put 2 "b", answered 2 (.stored none), out 3 (.get k), answered 3 (obj "a")])),
    ("object store: so may one refused, and one answered while another overlapped it",
      run [put 0 "a", answered 0 (.refused 500 ""), out 1 (.get k), answered 1 (obj "a")]
        && run [put 0 "a", put 1 "b", answered 1 (.stored none), answered 0 (.stored none),
          out 2 (.get k), answered 2 (obj "b")]
        && !run [put 0 "a", answered 0 (.stored none), put 1 "b", answered 1 (.stored none),
          out 2 (.get k), answered 2 (obj "a")]),
    ("object store: a delete answered leaves nothing",
      run [put 0 "a", answered 0 (.stored none), out 1 (.delete k), answered 1 .deleted,
          out 2 (.get k), answered 2 .missing]
        && !run [put 0 "a", answered 0 (.stored none), out 1 (.delete k), answered 1 .deleted,
          out 2 (.get k), answered 2 (obj "a")]),
    ("object store: a head says a key holds an object only when a write may have left one",
      run [put 0 "a", answered 0 (.stored none), out 1 (.head k), answered 1 (.found { size := 1 })]
        && !run [out 0 (.head k), answered 0 (.found { size := 1 })]
        && run [out 0 (.head k), answered 0 .missing]
        && !run [put 0 "a", answered 0 (.stored none), out 1 (.head k), answered 1 .missing]
        && run [put 0 "a", timedOut 0, out 1 (.head k), answered 1 .missing]),
    ("object store: a write granted to someone else is never answered, and may land or not",
      let srv : Rpc.Server (Outside.ObjectStore.State String String) _ _ Empty := Outside.ObjectStore.server
      let d := srv.receive srv.init ⟨0, 1000, .granted "k" "v"⟩
      let d := srv.receive d ⟨1, 1000, .get "k"⟩
      (srv.answer d 1 (.found "v")).isSome && (srv.answer d 1 .missing).isSome
        && (srv.answer d 1 (.found "w")).isNone && (srv.answer d 0 .stored).isNone
        && (srv.answer d 0 .refused).isNone),
    ("object store: a call is answered once, and only one that was made",
      !run [put 0 "a", answered 0 (.stored none), answered 0 (.stored none)]
        && !run [answered 0 (.stored none)]) ]

def tests : List (String × Bool) :=
  let vars := [("S3_BUCKET", "files"), ("AWS_ACCESS_KEY_ID", "test"), ("AWS_SECRET_ACCESS_KEY", "secret")]
  let read := fun extra => (Environment.read (S3.bucketReader "Files.") (extra ++ vars)).toOption.map (·.bucket)
  let region := [("S3_REGION", "eu-west-1")]
  [ ("S3 configuration keeps signing region independent of the endpoint",
      (read []).any (fun b => b.endpoint == .aws "us-east-1" && b.region == "us-east-1") &&
      (read region).any (fun b => b.endpoint == .aws "us-east-1" && b.region == "eu-west-1") &&
      (read (("S3_HOST", "custom.example") :: region)).any (·.endpoint.host == "custom.example")),
    ("S3 configuration requires a bucket and both explicit keys",
      vars.all fun v => (Environment.read (S3.bucketReader "Files.") (vars.erase v)).toOption.isNone) ]
    ++ xmlTests ++ callTests ++ interpretTests ++ modelTests

/-! ## Against the fake S3 of the test kit (`Lanes/Services/S3/Testing.lean`) -/

open Lanes.Testing.S3 (Fake follow)

/-- The fake S3 on a local port, with its bucket `videos`: the server, its port and what it holds. -/
def fake (creds : SigV4.Credentials) :
    Async (TCP.Socket.Server × UInt16 × IO.Ref Lanes.Testing.S3.State) := do
  let f ← Fake.start creds "videos"
  return (f.server, f.bucket.endpoint.port, f.state)

def bucketAt (tcpPort : UInt16) : Bucket :=
  { name := "videos", region := "us-east-1",
    endpoint := { host := "127.0.0.1", port := tcpPort, scheme := .http, addressing := .path } }

def config : Client.Config := { timeout_ms := 3000 }

def endToEnd : Async (List (String × Bool)) := do
  let store ← Fake.start creds
  let b := store.bucket
  let ex (op : Op) := exchange b creds op config
  let clip := bytes "0123456789 a video"
  let k := key "clips/a b/ሴ.mp4"
  let put ← ex (.put k clip (some "video/mp4"))
  let got ← ex (.get k)
  let part ← ex (.get k (some (.span 2 5 (by decide))))
  let tail ← ex (.get k (some (.final 5)))
  let head ← ex (.head k)
  let _ ← exchange b creds (.put (key "clips/b.mp4") (bytes "b")) config .unsigned
  let _ ← ex (.put (key "clips/c.mp4") (bytes "cc"))
  let _ ← ex (.put (key "thumbs/a.png") (bytes "png"))
  let once ← ex (.put (key "once/a") (bytes "first") (ifAbsent := true))
  let again ← ex (.put (key "once/a") (bytes "again") (ifAbsent := true))
  let onceKept ← ex (.get (key "once/a"))
  let rolled ← ex (.list "clips/" (some "/"))
  let first ← ex (.list "clips/" none none ⟨1, by decide⟩)
  let next := match first with | some (.listed p) => p.next | _ => none
  let second ← ex (.list "clips/" none next ⟨1, by decide⟩)
  let forged ← exchange b ({ creds with secretAccessKey := ⟨"not the secret"⟩ } : SigV4.Credentials)
    (.get k) config
  let withToken := { creds with sessionToken := some ⟨"tok"⟩ }
  let tokenStore ← Fake.start withToken
  let tokened ← exchange tokenStore.bucket withToken (.put k clip) config
  let untokened ← exchange tokenStore.bucket creds (.put k clip) config
  tokenStore.stop
  let deleted ← ex (.delete k)
  let gone ← ex (.get k)
  let goneHead ← ex (.head k)
  let expiry : SigV4.Expiry := ⟨600, by decide⟩
  let t ← now
  let upload := presign b creds t .put (key "up/a b.png") expiry (some "image/png")
  let uploaded ← follow upload .put (bytes "picture") [("content-type", "image/png")]
  let wrongType ← follow upload .put (bytes "picture") [("content-type", "text/html")]
  let download := presign b creds t .get (key "up/a b.png") expiry
  let downloaded ← follow download .get
  let tampered ← follow (download.replace "a%20b" "x") .get
  let keptPicture ← store.holds "up/a b.png"
  store.refuse 1
  let refused ← ex (.head (key "up/a b.png"))
  let afterRefusal ← ex (.head (key "up/a b.png"))
  let left ← store.refusing
  store.stop
  let kept ← store.keys
  return [
    ("s3 fake: a put is signed as S3 checks it, and stored", put.any (· matches .stored (some _))),
    ("s3 fake: a get brings it back, with its type",
      got == some (.object { size := clip.size, etag := some (Lanes.Testing.S3.etag clip), contentType := some "video/mp4" } clip)),
    ("s3 fake: a range, and the last bytes",
      part == some (.object { size := 4, contentType := some "video/mp4" } (bytes "2345"))
        && tail == some (.object { size := 5, contentType := some "video/mp4" } (bytes "video"))),
    ("s3 fake: a head, sent as HEAD and read without a body",
      head == some (.found { size := clip.size, etag := some (Lanes.Testing.S3.etag clip), contentType := some "video/mp4" })),
    ("s3 fake: a listing rolled up by a delimiter, and one page at a time",
      (match rolled with
        | some (.listed p) => p.entries.map (·.key) == ["clips/b.mp4", "clips/c.mp4"]
            && p.prefixes == ["clips/a b/"] && p.next.isNone
        | _ => false)
      && (match first, second with
        | some (.listed p), some (.listed q) => p.entries.map (·.key) == ["clips/a b/ሴ.mp4"]
            && p.next.isSome && q.entries.map (·.key) == ["clips/b.mp4"]
        | _, _ => false)),
    ("s3 fake: a body sent unsigned is accepted", kept.contains "clips/b.mp4"),
    ("s3 fake: a conditional put writes once, and its repeat is refused and writes nothing",
      once.any (· matches .stored _) && again == some (.refused 412 "PreconditionFailed")
        && (match onceKept with | some (.object _ body) => body == bytes "first" | _ => false)),
    ("s3 fake: a request signed with another secret is refused as S3 refuses it",
      forged == some (.refused 403 "SignatureDoesNotMatch")),
    ("s3 fake: a session token is sent and signed, and one missing refused",
      tokened.any (· matches .stored _) && untokened.any (· matches .refused 403 _)),
    ("s3 fake: deleted, then missing to a get and to a head",
      deleted == some .deleted && gone == some .missing && goneHead == some .missing),
    ("s3 fake: a presigned put, with the type it was signed for, stores",
      uploaded.any (·.status == 200) && wrongType.any (·.status == 403) && keptPicture),
    ("s3 fake: a presigned get brings it back, and a link changed is refused",
      (downloaded.map (·.body)) == some (bytes "picture") && tampered.any (·.status == 403)),
    ("s3 fake: told to refuse one request, it answers 503 to the next and then as before",
      refused == some (.refused 503 "") && afterRefusal.any (· matches .found _) && left == 0) ]

/-- Direct `S3.exchange` calls against the fake, and the run is one the model allows. -/
def conformance : Async (List (String × Bool)) := do
  let store ← Fake.start creds
  let b := store.bucket
  let k := key "k"
  let steps : List Op := [.get k, .put k (bytes "one"), .get k, .put k (bytes "two"), .get k,
    .delete k, .get k]
  let mut events : List TraceItem := []
  let mut answers : List (Nat × Rpc.Reply Answer) := []
  for (op, id) in steps.zipIdx do
    let call : Rpc.Call Op := ⟨id, 3000, op⟩
    events := events ++ [.inr (.ask id op), .inl (.call call)]
    let reply : Rpc.Reply Answer := match ← S3.exchange b creds op config with
      | some a => .answer a
      | none => .unknown
    answers := answers ++ [(id, reply)]
    events := events ++ [.inr (.reply id reply), .inl (.done id reply)]
  store.stop
  return [
    ("s3 client: each call answered, in the order made",
      answers.map (fun (_, a) => match a with | .answer a => a.modelled | .unknown => none)
        == [some .missing, some .stored, some (.found (bytes "one")), some .stored,
          some (.found (bytes "two")), some .deleted, some .missing]),
    ("s3 client: the run with the fake is one the model of an object store allows",
      run events) ]

/-- How long a call through `S3.exchange` to a store that never answers waits, with the call's
deadline and the client's timeout given, and its answer. -/
def waited (deadline_ms timeout_ms : Nat) : Async (Option (Rpc.Reply Answer) × Nat) := do
  let (server, port) ← Lanes.Testing.serve (fun _ => pure none)
  let b : Bucket := { name := "test", region := "us-east-1",
                      endpoint := { host := "127.0.0.1", port, scheme := .http, addressing := .path } }
  let start ← IO.monoMsNow
  let reply : Rpc.Reply Answer := match ← S3.exchange b creds (.get (key "k")) { timeout_ms := min deadline_ms timeout_ms } with
    | some a => .answer a
    | none => .unknown
  let took := (← IO.monoMsNow) - start
  server.close
  return (some reply, took)

/-- A call waits for its deadline or the client's timeout, whichever is shorter. -/
def deadlines : Async (List (String × Bool)) := do
  let (byDeadline, tookDeadline) ← waited 200 10000
  let (byTimeout, tookTimeout) ← waited 3000 200
  return [
    ("s3 client: a call not answered by its deadline is unknown then, not at the client's longer timeout",
      byDeadline == some .unknown && tookDeadline < 800),
    ("s3 client: a client's timeout shorter than the call's deadline holds",
      byTimeout == some .unknown && tookTimeout < 800) ]

/-- A failed transfer may leave no file. Make that a failed assertion on the transfer. -/
def downloaded? (path : System.FilePath) : IO (Option ByteArray) := do
  if ← path.pathExists then return some (← IO.FS.readBinFile path)
  return none

/-- S3 client end-to-end over real HTTPS/TLS (`put`, `get`, `head`, `delete`, parallel multipart
`upload`, streamed `uploadFile` + `downloadToFile`, and untrusted CA refusal). Skipped when
`openssl` is absent. -/
def tlsTests : Async (List (String × Bool)) := do
  unless ← LanesTests.Tls.hasOpenssl do
    return ← Lanes.Testing.skip "s3 tls: S3 client over HTTPS" .openssl
  let dir : System.FilePath := s!"/tmp/lanes-s3-tls-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "ca.cnf") LanesTests.Tls.config
    LanesTests.Tls.authority dir "ca"
    LanesTests.Tls.authority dir "other"
    LanesTests.Tls.leaf dir "good" "ca" "DNS:localhost,IP:127.0.0.1"
    let store ← Fake.startTls creds (dir / "good.pem") (dir / "good.key") "videos"
    try
      let b := store.bucket
      let tlsCfg : Client.Config := {
        timeout_ms := 5000
        trust := .file (dir / "ca.pem")
        maxResponseBytes := 16 * 1024 * 1024 }
      let untrustedCfg : Client.Config := {
        timeout_ms := 5000
        trust := .file (dir / "other.pem") }
      let k := key "tls/hello.txt"
      let payload := bytes "hello over https"
      let put ← exchange b creds (.put k payload (some "text/plain")) tlsCfg
      let got ← exchange b creds (.get k) tlsCfg
      let head ← exchange b creds (.head k) tlsCfg
      let del ← exchange b creds (.delete k) tlsCfg
      let gone ← exchange b creds (.get k) tlsCfg
      -- Untrusted CA must fail the TLS handshake.
      let untrusted ← exchange b creds (.head k) untrustedCfg
      -- Parallel multipart upload over TLS.
      let mib := 1024 ^ 2
      let mpBody := ByteArray.mk (Array.replicate (5 * mib) 84) ++ bytes "tls-end"
      let mpPlan := Multipart.Plan.auto (5 * mib + 7) (by decide)
      let kMp := key "tls/multipart.bin"
      let mpPhase ← S3.upload b creds (Multipart.Flow.start kMp mpPlan (some "application/octet-stream"))
        mpBody tlsCfg (backoff_ms := 0) (concurrency := ⟨2, by decide⟩)
      let mpGot ← exchange b creds (.get kMp) tlsCfg
      -- Streamed uploadFile + downloadToFile over TLS (with small maxResponseBytes).
      let srcPath := dir / "tls-src.bin"
      let dstPath := dir / "tls-dst.bin"
      IO.FS.writeBinFile srcPath mpBody
      let kStream := key "tls/streamed.bin"
      let upFilePhase ← S3.uploadFile b creds kStream srcPath (some "application/octet-stream")
        tlsCfg (backoff_ms := 0) (concurrency := ⟨2, by decide⟩)
      let streamCfg : Client.Config := { tlsCfg with maxResponseBytes := 65536 }
      let dlOutcome ← S3.downloadToFile b creds kStream dstPath none streamCfg
      let dstBody ← downloaded? dstPath
      return [
        ("s3 tls: put, get, head, and delete succeed over HTTPS with SigV4",
          b.endpoint.scheme == .https
            && put.any (· matches .stored (some _))
            && (match got with | some (.object info body) => body == payload && info.contentType == some "text/plain" | _ => false)
            && (match head with | some (.found info) => info.size == payload.size | _ => false)
            && del == some .deleted && gone == some .missing),
        ("s3 tls: an untrusted CA is refused by the TLS handshake",
          untrusted.isNone),
        ("s3 tls: parallel multipart upload completes over HTTPS with matching object bytes",
          (mpPhase matches .done (some _))
            && (match mpGot with | some (.object _ body) => body == mpBody | _ => false)),
        ("s3 tls: uploadFile and downloadToFile stream a multi-part object over HTTPS",
          (upFilePhase matches .done (some _))
            && (match dlOutcome with | .answered (.found info) => info.size == mpBody.size | _ => false)
            && dstBody == some mpBody) ]
    finally
      store.stop
  finally
    discard (IO.FS.removeDirAll dir).toBaseIO

def live : Async (List (String × Bool)) := do
  return (← endToEnd) ++ (← conformance) ++ (← deadlines) ++ (← tlsTests)

end LanesTests.S3
