"""Stripe's Python library as the reference for `Tests/Oracle/Stripe.lean`: the request it sends
to make a PaymentIntent, and its check of a webhook's signature.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). Ops: request, verify.

For request, the input is JSON: the secret key, the idempotency key, the amount, the currency,
the metadata's pairs, the payment method, the customer or null, and the body our client wrote.
The library is given the same payment through `StripeClient`, with an HTTP client that sends
nothing and keeps the request. The answer is the method, the path, the three headers our client
writes, the pairs `urllib.parse.parse_qsl` reads from the library's body, and the pairs it reads
from ours.

For verify, the input is JSON: the body, the `Stripe-Signature` header, the endpoint's secret, the
tolerance and the time, which `time.time` is made to give. The answer is whether
`WebhookSignature.verify_header` takes it.
"""

import json
import sys
import time
import urllib.parse

import stripe


class Capture(stripe.HTTPClient):
    name = "capture"

    def request(self, method, url, headers, post_data=None, *, _usage=None):
        self.seen = (method, url, dict(headers), post_data)
        return '{"id": "pi_1", "object": "payment_intent"}', 200, {}

    def close(self):
        pass


def pairs(body):
    return [list(p) for p in urllib.parse.parse_qsl(body, keep_blank_values=True, strict_parsing=True)]


def request(case):
    capture = Capture()
    client = stripe.StripeClient(case["secret"], http_client=capture, max_network_retries=0)
    params = {"amount": case["amount"], "currency": case["currency"]}
    if case["metadata"]:
        params["metadata"] = dict(case["metadata"])
    params["payment_method"] = case["method"]
    params["confirm"] = True
    params["automatic_payment_methods"] = {"enabled": True, "allow_redirects": "never"}
    if case["customer"] is not None:
        params["customer"] = case["customer"]
        params["off_session"] = True
    client.v1.payment_intents.create(params, {"idempotency_key": case["key"]})
    method, url, headers, body = capture.seen
    return {"method": method, "path": urllib.parse.urlsplit(url).path,
            "authorization": headers["Authorization"], "key": headers["Idempotency-Key"],
            "content-type": headers["Content-Type"],
            "fields": pairs(body), "read": pairs(case["body"])}


def verify(case):
    time.time = lambda: case["now"]
    try:
        return stripe.WebhookSignature.verify_header(
            case["payload"], case["header"], case["secret"], case["tolerance"])
    except stripe.SignatureVerificationError:
        return False


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            if c["op"] not in ("request", "verify"):
                raise SystemExit("unknown op " + c["op"])
            case = json.loads(bytes.fromhex(c["in"]).decode("utf-8"))
            run = request if c["op"] == "request" else verify
            out.write(json.dumps({"id": c["id"], "ok": True, "out": run(case)}, ensure_ascii=False) + "\n")


main()
