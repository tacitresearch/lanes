// Servers that the HTTPS client must refuse, and what Go's crypto/tls makes of them.
//
// `tls <ca.pem>` makes an authority, writes its certificate to <ca.pem>, and serves HTTPS on
// 127.0.0.1, a port for each case, with a certificate made for it: `good` (from the authority,
// for localhost and 127.0.0.1), `expired` (the same, its time over), `wronghost` (from the
// authority, for elsewhere.example), `selfsigned` (for localhost, signed by its own key) and
// `unknownroot` (for localhost, from an authority not trusted). For each it prints a line
// `<case> <port> <verdict>`, where the verdict is `ok` when a client of crypto/tls that trusts
// only the authority and asks for localhost completes the handshake and `refused` when it does
// not; then it serves until its standard input closes. Every request is answered
// `hello over tls`.
package main

import (
	"bufio"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/pem"
	"fmt"
	"io"
	"log"
	"math/big"
	"net"
	"net/http"
	"os"
	"time"
)

type issuer struct {
	cert *x509.Certificate
	key  *ecdsa.PrivateKey
}

func check(err error) {
	if err != nil {
		panic(err)
	}
}

func newKey() *ecdsa.PrivateKey {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	check(err)
	return key
}

func authority(name string) issuer {
	key := newKey()
	now := time.Now()
	tmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: name},
		NotBefore:             now.Add(-time.Hour),
		NotAfter:              now.Add(24 * time.Hour),
		IsCA:                  true,
		BasicConstraintsValid: true,
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	check(err)
	cert, err := x509.ParseCertificate(der)
	check(err)
	return issuer{cert, key}
}

// leaf is a server's certificate for `names` from `by`, or signed by its own key when `by` is
// nil, valid from `from` to `until`.
func leaf(by *issuer, names []string, ips []net.IP, from, until time.Time) tls.Certificate {
	key := newKey()
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(2),
		Subject:      pkix.Name{CommonName: "Lanes oracle"},
		NotBefore:    from,
		NotAfter:     until,
		DNSNames:     names,
		IPAddresses:  ips,
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	parent, signer := tmpl, key
	if by != nil {
		parent, signer = by.cert, by.key
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, parent, &key.PublicKey, signer)
	check(err)
	return tls.Certificate{Certificate: [][]byte{der}, PrivateKey: key}
}

func serve(cert tls.Certificate) int {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	check(err)
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.WriteString(w, "hello over tls\n")
	})
	server := &http.Server{
		Handler:   handler,
		TLSConfig: &tls.Config{Certificates: []tls.Certificate{cert}},
		ErrorLog:  log.New(io.Discard, "", 0),
	}
	go server.Serve(tls.NewListener(ln, server.TLSConfig))
	return ln.Addr().(*net.TCPAddr).Port
}

func verdict(port int, roots *x509.CertPool) string {
	conn, err := tls.Dial("tcp", fmt.Sprintf("127.0.0.1:%d", port),
		&tls.Config{RootCAs: roots, ServerName: "localhost"})
	if err != nil {
		return "refused"
	}
	conn.Close()
	return "ok"
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: tls <ca.pem>")
		os.Exit(2)
	}
	ca := authority("Lanes oracle authority")
	rogue := authority("Lanes oracle rogue")
	check(os.WriteFile(os.Args[1], pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: ca.cert.Raw}), 0o600))
	roots := x509.NewCertPool()
	roots.AddCert(ca.cert)
	now := time.Now()
	local := []string{"localhost"}
	loopback := []net.IP{net.IPv4(127, 0, 0, 1)}
	cases := []struct {
		name string
		cert tls.Certificate
	}{
		{"good", leaf(&ca, local, loopback, now.Add(-time.Hour), now.Add(24*time.Hour))},
		{"expired", leaf(&ca, local, loopback, now.Add(-48*time.Hour), now.Add(-24*time.Hour))},
		{"wronghost", leaf(&ca, []string{"elsewhere.example"}, nil, now.Add(-time.Hour), now.Add(24*time.Hour))},
		{"selfsigned", leaf(nil, local, loopback, now.Add(-time.Hour), now.Add(24*time.Hour))},
		{"unknownroot", leaf(&rogue, local, loopback, now.Add(-time.Hour), now.Add(24*time.Hour))},
	}
	out := bufio.NewWriter(os.Stdout)
	for _, c := range cases {
		port := serve(c.cert)
		fmt.Fprintf(out, "%s %d %s\n", c.name, port, verdict(port, roots))
	}
	check(out.Flush())
	io.Copy(io.Discard, os.Stdin)
}
