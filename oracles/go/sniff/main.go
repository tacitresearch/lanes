// Ops: sniff (a body's bytes in; the type http.DetectContentType gives it).
package main

import (
	"net/http"

	"lanes/oracles/internal/cases"
)

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "sniff":
			return http.DetectContentType(in), true
		}
		panic("unknown op " + op)
	})
}
