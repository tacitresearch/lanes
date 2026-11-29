// Ops: format (eight bytes in, a binary64's bits big-endian; what strconv.FormatFloat writes for
// it with 'g' and -1) and parse (a decimal in; the bits of what strconv.ParseFloat reads, in hex,
// "nan" for a NaN, and an infinity for a number out of range, as IEEE 754 rounds it).
package main

import (
	"encoding/binary"
	"errors"
	"math"
	"strconv"

	"lanes/oracles/internal/cases"
)

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "format":
			return strconv.FormatFloat(math.Float64frombits(binary.BigEndian.Uint64(in)), 'g', -1, 64), true
		case "parse":
			x, err := strconv.ParseFloat(string(in), 64)
			if err != nil && !errors.Is(err, strconv.ErrRange) {
				return nil, false
			}
			if math.IsNaN(x) {
				return "nan", true
			}
			return strconv.FormatUint(math.Float64bits(x), 16), true
		}
		panic("unknown op " + op)
	})
}
