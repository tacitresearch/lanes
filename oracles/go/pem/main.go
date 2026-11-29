// Ops: decode (text in; the first block pem.Decode reads, its type, bytes in hex and number of
// headers, and the text after it) and encode (a label, LF, then bytes; what pem.EncodeToMemory
// writes).
package main

import (
	"bytes"
	"encoding/hex"
	"encoding/pem"

	"lanes/oracles/internal/cases"
)

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "decode":
			block, rest := pem.Decode(in)
			if block == nil {
				return nil, false
			}
			return map[string]any{"type": block.Type, "bytes": hex.EncodeToString(block.Bytes),
				"headers": len(block.Headers), "rest": string(rest)}, true
		case "encode":
			label, data, _ := bytes.Cut(in, []byte("\n"))
			return string(pem.EncodeToMemory(&pem.Block{Type: string(label), Bytes: data})), true
		}
		panic("unknown op " + op)
	})
}
