/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.MediaType

/-!
The media type of a file by its extension, for the file types the web serves: text, scripts,
images, fonts, audio, video, documents and archives. The names are IANA's, and agree with
Go's `mime.TypeByExtension` over FreeDesktop's database (shared-mime-info 2.4) but where the table says
(`oracles/README.md`). A text type says its charset is UTF-8, as Go's do.

The extension has its dot (`.html`) and is matched in any ASCII case.
-/

@[expose] public section

namespace Lanes.MediaType

private def of (type subtype : String) : MediaType := { type, subtype }

private def text (subtype : String) : MediaType := { type := "text", subtype, params := [("charset", "utf-8")] }

/-- The extensions, in lowercase, and their types. -/
@[no_expose] def byExtension : List (String × MediaType) :=
  [ (".html", text "html"), (".htm", text "html"), (".css", text "css"),
    (".js", text "javascript"), (".mjs", text "javascript"), (".txt", text "plain"),
    (".csv", text "csv"), (".md", text "markdown"), (".xml", text "xml"),
    (".ics", text "calendar"), (".vcf", text "vcard"), (".vtt", text "vtt"),
    (".json", of "application" "json"), (".jsonld", of "application" "ld+json"),
    (".webmanifest", of "application" "manifest+json"), (".wasm", of "application" "wasm"),
    (".xhtml", of "application" "xhtml+xml"), (".atom", of "application" "atom+xml"),
    (".rss", of "application" "rss+xml"), (".yaml", of "application" "yaml"),
    (".yml", of "application" "yaml"), (".toml", of "application" "toml"),
    (".pdf", of "application" "pdf"), (".rtf", of "application" "rtf"),
    (".epub", of "application" "epub+zip"), (".zip", of "application" "zip"),
    (".gz", of "application" "gzip"), (".tar", of "application" "x-tar"),
    (".zst", of "application" "zstd"), (".doc", of "application" "msword"),
    (".docx", of "application" "vnd.openxmlformats-officedocument.wordprocessingml.document"),
    (".xls", of "application" "vnd.ms-excel"),
    (".xlsx", of "application" "vnd.openxmlformats-officedocument.spreadsheetml.sheet"),
    (".ppt", of "application" "vnd.ms-powerpoint"),
    (".pptx", of "application" "vnd.openxmlformats-officedocument.presentationml.presentation"),
    (".odt", of "application" "vnd.oasis.opendocument.text"),
    (".ods", of "application" "vnd.oasis.opendocument.spreadsheet"),
    (".odp", of "application" "vnd.oasis.opendocument.presentation"),
    (".png", of "image" "png"), (".apng", of "image" "apng"), (".jpg", of "image" "jpeg"),
    (".jpeg", of "image" "jpeg"), (".gif", of "image" "gif"), (".webp", of "image" "webp"),
    (".avif", of "image" "avif"), (".jxl", of "image" "jxl"), (".svg", of "image" "svg+xml"),
    (".ico", of "image" "vnd.microsoft.icon"), (".bmp", of "image" "bmp"),
    (".tif", of "image" "tiff"), (".tiff", of "image" "tiff"),
    (".woff", of "font" "woff"), (".woff2", of "font" "woff2"), (".ttf", of "font" "ttf"),
    (".otf", of "font" "otf"),
    (".mp3", of "audio" "mpeg"), (".m4a", of "audio" "mp4"), (".ogg", of "audio" "ogg"),
    (".oga", of "audio" "ogg"), (".opus", of "audio" "ogg"), (".flac", of "audio" "flac"),
    (".aac", of "audio" "aac"), (".wav", of "audio" "wav"),
    (".mp4", of "video" "mp4"), (".m4v", of "video" "mp4"), (".webm", of "video" "webm"),
    (".ogv", of "video" "ogg"), (".mov", of "video" "quicktime"), (".mpeg", of "video" "mpeg"),
    (".mpg", of "video" "mpeg"),
    (".glb", of "model" "gltf-binary"), (".gltf", of "model" "gltf+json") ]

/-- The type of a file whose name ends in `ext`, such as `.html`; `none` for one the table does
not know, which a server sends as `application/octet-stream`. -/
def ofExtension? (ext : String) : Option MediaType := byExtension.lookup ext.toLower

end Lanes.MediaType
