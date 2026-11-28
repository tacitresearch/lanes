// Ops: parse (text in; the media type mime.ParseMediaType reads, its parameters, and
// mime.FormatMediaType of the two); extension (an extension in; mime.TypeByExtension's type, or
// refused when it has none).
//
// TypeByExtension adds the machine's MIME database to Go's small table, so the answers to
// extension depend on it: the program refuses to answer one without FreeDesktop's database
// (shared-mime-info), the one Go reads first and the one the answers were recorded with.
package main

import (
	"fmt"
	"mime"
	"os"

	"lanes/oracles/internal/cases"
)

func freedesktop() bool {
	for _, f := range []string{"/usr/local/share/mime/globs2", "/usr/share/mime/globs2"} {
		if _, err := os.Stat(f); err == nil {
			return true
		}
	}
	return false
}

func main() {
	checked := false
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "parse":
			t, params, err := mime.ParseMediaType(string(in))
			if err != nil {
				return nil, false
			}
			return map[string]any{"type": t, "params": params, "format": mime.FormatMediaType(t, params)}, true
		case "extension":
			if !checked && !freedesktop() {
				fmt.Fprintln(os.Stderr, "mime: extension needs FreeDesktop's MIME database (shared-mime-info)")
				os.Exit(2)
			}
			checked = true
			t := mime.TypeByExtension(string(in))
			return t, t != ""
		}
		panic("unknown op " + op)
	})
}
