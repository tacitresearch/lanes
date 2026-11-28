// Ops: encode (UTF-8 text in; its UTF-16 code units, big-endian, in hex), length (UTF-8 text in;
// the number of code units) and decode (code units in, big-endian; the text).
package main

import (
	"encoding/hex"
	"unicode/utf16"
	"unicode/utf8"

	"lanes/oracles/internal/cases"
)

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "encode", "length":
			if !utf8.Valid(in) {
				return nil, false
			}
			units := utf16.Encode([]rune(string(in)))
			if op == "length" {
				return len(units), true
			}
			out := make([]byte, 0, 2*len(units))
			for _, u := range units {
				out = append(out, byte(u>>8), byte(u))
			}
			return hex.EncodeToString(out), true
		case "decode":
			if len(in)%2 != 0 {
				return nil, false
			}
			units := make([]uint16, len(in)/2)
			for i := range units {
				units[i] = uint16(in[2*i])<<8 | uint16(in[2*i+1])
			}
			return string(utf16.Decode(units)), true
		}
		panic("unknown op " + op)
	})
}
