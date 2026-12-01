"""W3C Trace Context as OpenTelemetry's Python propagator reads it, for
`Tests/Oracle/TraceContext.lean`.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex of UTF-8}),
and answers one per line ({"id", "ok", "out"}). Ops:

- traceparent: the header given to `TraceContextTextMapPropagator.extract`; the answer is the
  span context it gives, {"trace", "span": lowercase hex, "flags": n}, and a refusal when it
  gives none;
- tracestate: the header given to `extract` beside a valid traceparent; the answer is the
  members of the trace state it gives, as [key, value] pairs, none when it drops them;
- traces, metrics, logs: an `ExportTraceServiceRequest`, `ExportMetricsServiceRequest` or
  `ExportLogsServiceRequest` described in proto3's JSON mapping, made by `json_format.ParseDict`;
  the answer is what `SerializeToString(deterministic=True)` writes, in hex.
"""

import json
import sys

from google.protobuf import json_format
from opentelemetry import trace
from opentelemetry.proto.collector.logs.v1.logs_service_pb2 import ExportLogsServiceRequest
from opentelemetry.proto.collector.metrics.v1.metrics_service_pb2 import (
    ExportMetricsServiceRequest,
)
from opentelemetry.proto.collector.trace.v1.trace_service_pb2 import ExportTraceServiceRequest
from opentelemetry.trace.propagation.tracecontext import TraceContextTextMapPropagator

PROPAGATOR = TraceContextTextMapPropagator()
EXPORTS = {"traces": ExportTraceServiceRequest, "metrics": ExportMetricsServiceRequest,
           "logs": ExportLogsServiceRequest}
PARENT = "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01"


def extract(headers):
    context = PROPAGATOR.extract(headers)
    return trace.get_current_span(context).get_span_context()


def answer(op, text):
    if op == "traceparent":
        span = extract({"traceparent": text})
        if not span.is_valid:
            raise ValueError("no span context")
        return {"trace": format(span.trace_id, "032x"), "span": format(span.span_id, "016x"),
                "flags": int(span.trace_flags)}
    if op == "tracestate":
        span = extract({"traceparent": PARENT, "tracestate": text})
        if not span.is_valid:
            raise SystemExit("the fixed traceparent was refused")
        return [[k, v] for k, v in span.trace_state.items()]
    if op in EXPORTS:
        message = json_format.ParseDict(json.loads(text), EXPORTS[op]())
        return message.SerializeToString(deterministic=True).hex()
    raise SystemExit("unknown op " + op)


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            try:
                text = bytes.fromhex(c["in"]).decode("utf-8")
                result = {"id": c["id"], "ok": True, "out": answer(c["op"], text)}
            except SystemExit:
                raise
            except Exception:  # pylint: disable=broad-except
                result = {"id": c["id"], "ok": False}
            out.write(json.dumps(result) + "\n")


main()
