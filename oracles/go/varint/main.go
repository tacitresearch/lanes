// Ops: uvarint and varint (bytes in; the number binary.Uvarint or binary.Varint reads, in decimal,
// and the bytes it takes), putuvarint and putvarint (eight bytes in, the number big-endian; what
// binary.AppendUvarint or binary.AppendVarint writes, in hex).
package main

import (
	"encoding/binary"
	"encoding/hex"
	"strconv"

	"lanes/oracles/internal/cases"
)

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "uvarint":
			v, n := binary.Uvarint(in)
			if n <= 0 {
				return nil, false
			}
			return map[string]any{"value": strconv.FormatUint(v, 10), "n": n}, true
		case "varint":
			v, n := binary.Varint(in)
			if n <= 0 {
				return nil, false
			}
			return map[string]any{"value": strconv.FormatInt(v, 10), "n": n}, true
		case "putuvarint":
			return hex.EncodeToString(binary.AppendUvarint(nil, binary.BigEndian.Uint64(in))), true
		case "putvarint":
			return hex.EncodeToString(binary.AppendVarint(nil, int64(binary.BigEndian.Uint64(in)))), true
		}
		panic("unknown op " + op)
	})
}
