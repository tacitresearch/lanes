// Ops: parse (text in; the media type mime.ParseMediaType reads, its parameters, and
// mime.FormatMediaType of the two); extension (an extension in; mime.TypeByExtension's type, or
// refused when it has none).
//
// TypeByExtension adds a MIME database to Go's small table, and on unix reads the machine's.
// So that the answers are the same on every machine, Go's own loader is pointed at the database
// pinned beside this program, `globs2` (FreeDesktop's shared-mime-info 2.4, as Ubuntu 24.04's
// package 2.4-4 installs it), and at no mime.types file, built with the Go that
// `oracles/go/go.mod` names: the lists of files it reads are set
// through go:linkname, which is why the program is built with -checklinkname=0.
package main

import (
	_ "embed"
	"fmt"
	"mime"
	"os"
	"path/filepath"
	"runtime"
	_ "unsafe"

	"lanes/oracles/internal/cases"
)

//go:embed globs2
var pinnedGlobs []byte

//go:linkname mimeGlobs mime.mimeGlobs
var mimeGlobs []string

//go:linkname typeFiles mime.typeFiles
var typeFiles []string

// pin points mime at a copy of the pinned database, before anything in mime reads one.
func pin() (cleanup func()) {
	dir, err := os.MkdirTemp("", "lanes-mime-")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	path := filepath.Join(dir, "globs2")
	if err := os.WriteFile(path, pinnedGlobs, 0o644); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	mimeGlobs = []string{path}
	typeFiles = nil
	// Read it now, while the file is there: mime loads its database once. Each check is an
	// answer only the pinned file gives with Go 1.24.7's own table: .py is in no Go's table, and
	// .webm is audio/webm in newer FreeDesktop databases and in Go 1.26's table, which wins over
	// any database.
	for ext, want := range map[string]string{".py": "text/x-python; charset=utf-8", ".webm": "video/webm"} {
		if got := mime.TypeByExtension(ext); got != want {
			fmt.Fprintf(os.Stderr, "mime: %s is %q, not the pinned database's %q: another database or another Go (%s)\n",
				ext, got, want, runtime.Version())
			os.Exit(2)
		}
	}
	return func() { os.RemoveAll(dir) }
}

func main() {
	defer pin()()
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "parse":
			t, params, err := mime.ParseMediaType(string(in))
			if err != nil {
				return nil, false
			}
			return map[string]any{"type": t, "params": params, "format": mime.FormatMediaType(t, params)}, true
		case "extension":
			t := mime.TypeByExtension(string(in))
			return t, t != ""
		}
		panic("unknown op " + op)
	})
}
