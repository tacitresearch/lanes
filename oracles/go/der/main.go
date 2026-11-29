// Ops, each reading one DER element with nothing after it, through encoding/asn1's Unmarshal:
// tree (the element as a RawValue, and so its children), int (a *big.Int, in decimal), oid (an
// ObjectIdentifier), bits (a BitString), bool, time (a time.Time, as seconds since 1970).
// And what Marshal writes, in hex: put-int (a decimal number in), put-oid (arcs between dots in),
// put-time (seconds since 1970 in).
package main

import (
	"encoding/asn1"
	"encoding/hex"
	"math/big"
	"strconv"
	"strings"
	"time"

	"lanes/oracles/internal/cases"
)

func walk(raw asn1.RawValue) (any, bool) {
	if !raw.IsCompound {
		return map[string]any{"class": raw.Class, "tag": raw.Tag, "content": hex.EncodeToString(raw.Bytes)}, true
	}
	children := []any{}
	rest := raw.Bytes
	for len(rest) > 0 {
		var child asn1.RawValue
		var err error
		rest, err = asn1.Unmarshal(rest, &child)
		if err != nil {
			return nil, false
		}
		c, ok := walk(child)
		if !ok {
			return nil, false
		}
		children = append(children, c)
	}
	return map[string]any{"class": raw.Class, "tag": raw.Tag, "children": children}, true
}

func whole(in []byte, value any) bool {
	rest, err := asn1.Unmarshal(in, value)
	return err == nil && len(rest) == 0
}

func marshal(value any) (any, bool) {
	out, err := asn1.Marshal(value)
	if err != nil {
		return nil, false
	}
	return hex.EncodeToString(out), true
}

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "tree":
			var raw asn1.RawValue
			if !whole(in, &raw) {
				return nil, false
			}
			return walk(raw)
		case "int":
			var n *big.Int
			if !whole(in, &n) {
				return nil, false
			}
			return n.String(), true
		case "oid":
			var oid asn1.ObjectIdentifier
			if !whole(in, &oid) {
				return nil, false
			}
			return []int(oid), true
		case "bits":
			var bits asn1.BitString
			if !whole(in, &bits) {
				return nil, false
			}
			return map[string]any{"bytes": hex.EncodeToString(bits.Bytes), "unused": len(bits.Bytes)*8 - bits.BitLength}, true
		case "bool":
			var b bool
			if !whole(in, &b) {
				return nil, false
			}
			return b, true
		case "time":
			var t time.Time
			if !whole(in, &t) {
				return nil, false
			}
			return strconv.FormatInt(t.Unix(), 10), true
		case "put-int":
			n, ok := new(big.Int).SetString(string(in), 10)
			if !ok {
				panic("put-int: not a number")
			}
			return marshal(n)
		case "put-oid":
			var oid asn1.ObjectIdentifier
			for _, arc := range strings.Split(string(in), ".") {
				n, err := strconv.Atoi(arc)
				if err != nil {
					panic("put-oid: not arcs")
				}
				oid = append(oid, n)
			}
			return marshal(oid)
		case "put-time":
			seconds, err := strconv.ParseInt(string(in), 10, 64)
			if err != nil {
				panic("put-time: not a number")
			}
			return marshal(time.Unix(seconds, 0).UTC())
		}
		panic("unknown op " + op)
	})
}
