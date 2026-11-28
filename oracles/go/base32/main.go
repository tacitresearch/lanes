// Ops: encode-<name> (raw bytes in, text out) and decode-<name> (text in, hex out), for Go's
// standard encoding, padded ("std") and without padding ("rawstd").
package main

import (
	"encoding/base32"
	"encoding/hex"
	"strings"

	"lanes/oracles/internal/cases"
)

var encodings = map[string]*base32.Encoding{
	"std":    base32.StdEncoding,
	"rawstd": base32.StdEncoding.WithPadding(base32.NoPadding),
}

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		kind, name, _ := strings.Cut(op, "-")
		enc, found := encodings[name]
		if !found {
			panic("unknown op " + op)
		}
		switch kind {
		case "encode":
			return enc.EncodeToString(in), true
		case "decode":
			out, err := enc.DecodeString(string(in))
			if err != nil {
				return nil, false
			}
			return hex.EncodeToString(out), true
		}
		panic("unknown op " + op)
	})
}
