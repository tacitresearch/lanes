// Ops: parse (text in; the media type mime.ParseMediaType reads, its parameters, and
// mime.FormatMediaType of the two); extension (an extension in; mime.TypeByExtension's type, or
// refused when it has none).
//
// TypeByExtension adds a MIME database to Go's small table, and on unix reads the machine's.
// So that the answers are the same on every machine, Go's own loader is pointed at the database
// pinned beside this program, `globs2` (FreeDesktop's shared-mime-info 2.4, as Ubuntu 24.04's
// package 2.4-4 installs it), and at no mime.types file: the lists of files it reads are set
// through go:linkname, which is why the program is built with -checklinkname=0.
package main

import (
	_ "embed"
	"fmt"
	"mime"
	"os"
	"path/filepath"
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
	// Read it now, while the file is there: mime loads its database once. .py is in it and
	// not in Go's own table.
	if mime.TypeByExtension(".py") == "" {
		fmt.Fprintln(os.Stderr, "mime: the pinned database was not read")
		os.Exit(2)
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
