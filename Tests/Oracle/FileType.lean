/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic

/-! `MediaType.ofExtension?` against Go's `mime.TypeByExtension`, over the pinned FreeDesktop database `oracles/go/mime/globs2`. -/

namespace Tests.Oracle.FileType

open Lanes

def answer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "extension", some s => (MediaType.ofExtension? s).map (.str ·.format)
  | _, _ => none

def tests : List (String × Bool) :=
  [ ("file type: every entry is a lowercase extension and a media type parse reads back",
      MediaType.byExtension.all fun (ext, m) =>
        ext.startsWith "." && ext.toLower == ext && MediaType.parse m.format == some m),
    ("file type: each extension once",
      (MediaType.byExtension.map (·.1)).Nodup),
    ("file type: any ASCII case, the dot needed",
      (MediaType.ofExtension? ".HTML").map (·.format) == some "text/html; charset=utf-8"
        && (MediaType.ofExtension? ".Png").map (·.format) == some "image/png"
        && (MediaType.ofExtension? "png").isNone && (MediaType.ofExtension? ".unknown").isNone) ]

/-- Extensions FreeDesktop's database gives another type, or none, with the reason ours differs. -/
def decided : List (String × String) :=
  [ (".otf", "font/otf is OpenType's type (RFC 8081); FreeDesktop's database gives .otf to \
      OpenDocument's formula templates"),
    (".wav", "audio/wav is the name browsers and WHATWG use; FreeDesktop's database gives IANA's \
      audio/vnd.wave"),
    (".webmanifest", "W3C's Web App Manifest registers application/manifest+json; FreeDesktop's \
      database has no .webmanifest") ]

def known (c : Case) (go : Answer) : Option String :=
  match String.fromUTF8? c.input with
  | none => none
  | some ext =>
    match answer c, go with
    | none, some _ =>
      if ext.toList.any (fun c => c.toNat ≥ 128) then
        some "Go lowers letters that are not ASCII, so İ is an i and the Kelvin sign a k; ours only ASCII"
      else some "Go adds FreeDesktop's database (the pinned one); ours is a table of the types the web serves"
    | _, _ => decided.lookup ext.toLower

def tableExts : List String := MediaType.byExtension.map (·.1)

/-- Go's own table, and some of FreeDesktop's that ours leaves out. -/
def others : List String :=
  [".avif", ".css", ".gif", ".htm", ".html", ".jpeg", ".jpg", ".js", ".json", ".mjs", ".pdf",
    ".png", ".svg", ".wasm", ".webp", ".xml", ".py", ".c", ".C", ".sh", ".exe", ".tgz", ".ts",
    ".lean", ".map", ".bin", ".eot", ".avi", ".mkv", ".heic"]

def alphabet : List Char := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.-_+ ".toList ++ ['é', 'İ', 'K']

def flipCase (s : String) : Gen String := do
  return String.ofList (← s.toList.mapM fun c => do
    if ← Gen.chance 30 then return if c.isLower then c.toUpper else c.toLower else return c)

def case : Gen Case := do
  let ext ← if ← Gen.chance 80 then Gen.pick tableExts else Gen.pick others
  let ext ← match ← Gen.below 10 with
    | 0 | 1 | 2 => flipCase ext
    | 3 => Gen.mutate alphabet ext
    | 4 => pure (String.ofList (ext.toList.drop 1))
    | 5 => pure ("." ++ (← Gen.text alphabet 6))
    | _ => pure ext
  return text ext "extension"

def package : Package where
  name := "extension"
  reference := .go "mime"
  answers := "extensions.jsonl"
  edges := ((tableExts ++ others).map (text · "extension")) ++
    [".HTML", ".Png", "html", "", ".", ".İco", ".mKv", ".html.gz", "a.html"].map (text · "extension")
  case := case
  answer := answer
  known := known

end Tests.Oracle.FileType
