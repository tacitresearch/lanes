// Ops: parse (an address in, as RFC 5322 §3.4 writes one; net/mail's ParseAddress reads it, and
// the answer is its addr-spec and its display name) and list (addresses between commas;
// ParseAddressList reads them).
package main

import (
	"net/mail"

	"lanes/oracles/internal/cases"
)

type address struct {
	Address string `json:"address"`
	Name    string `json:"name"`
}

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "parse":
			a, err := mail.ParseAddress(string(in))
			if err != nil {
				return nil, false
			}
			return address{Address: a.Address, Name: a.Name}, true
		case "list":
			list, err := mail.ParseAddressList(string(in))
			if err != nil {
				return nil, false
			}
			out := make([]address, len(list))
			for i, a := range list {
				out[i] = address{Address: a.Address, Name: a.Name}
			}
			return out, true
		}
		panic("unknown op " + op)
	})
}
