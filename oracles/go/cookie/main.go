// Ops: cookie (a Cookie header in; the name and value of each cookie http.ParseCookie reads,
// in order) and set-cookie (a Set-Cookie header in; the cookie http.ParseSetCookie reads). A
// value is given as it was written: Go strips a value's double quotes and says so in Quoted,
// and they are put back. A Max-Age is given as the attribute said it: Go's MaxAge 0 is none,
// and -1 is Max-Age=0.
package main

import (
	"net/http"

	"lanes/oracles/internal/cases"
)

func written(c *http.Cookie) string {
	if c.Quoted {
		return `"` + c.Value + `"`
	}
	return c.Value
}

func sameSite(m http.SameSite) string {
	switch m {
	case http.SameSiteLaxMode:
		return "Lax"
	case http.SameSiteStrictMode:
		return "Strict"
	case http.SameSiteNoneMode:
		return "None"
	}
	return ""
}

func main() {
	cases.Run(func(op string, in []byte) (any, bool) {
		switch op {
		case "cookie":
			cs, err := http.ParseCookie(string(in))
			if err != nil {
				return nil, false
			}
			out := []map[string]any{}
			for _, c := range cs {
				out = append(out, map[string]any{"name": c.Name, "value": written(c)})
			}
			return out, true
		case "set-cookie":
			c, err := http.ParseSetCookie(string(in))
			if err != nil {
				return nil, false
			}
			var maxAge any
			switch {
			case c.MaxAge > 0:
				maxAge = c.MaxAge
			case c.MaxAge < 0:
				maxAge = 0
			}
			unparsed := c.Unparsed
			if unparsed == nil {
				unparsed = []string{}
			}
			return map[string]any{"name": c.Name, "value": written(c), "path": c.Path,
				"domain": c.Domain, "maxAge": maxAge, "httpOnly": c.HttpOnly, "secure": c.Secure,
				"sameSite": sameSite(c.SameSite), "unparsed": unparsed}, true
		}
		panic("unknown op " + op)
	})
}
