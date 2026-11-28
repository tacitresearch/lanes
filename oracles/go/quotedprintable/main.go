// Ops: decode (quoted-printable text in; the bytes mime/quotedprintable's reader reads, in hex).
package main

import (
	"bytes"
	"encoding/hex"
	"io"
	"mime/quotedprintable"

	"lanes/oracles/internal/cases"
)

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "decode":
			out, err := io.ReadAll(quotedprintable.NewReader(bytes.NewReader(in)))
			if err != nil {
				return nil, false
			}
			return hex.EncodeToString(out), true
		}
		panic("unknown op " + op)
	})
}
