"""RESP as hiredis reads and writes it, for `LanesTests/Redis/Resp.lean`.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). hiredis is the C library the hiredis wheel ships,
pinned in `requirements.txt`, loaded with ctypes and never through the wheel's Python reader,
which loses the types of replies. The program refuses a hiredis of another version than
`VERSION`. Ops:

- read: the input is fed to one `redisReader`, and the replies are taken until it has no
  whole one. The answer is {"replies": each described as `describe` writes it, "then": "more"
  when the reader waits for more bytes, "error" when it refused them}.
- command: the input is read as one reply, which must be an array of bulk strings; the answer
  is what `redisFormatCommandArgv` writes of them, in hex. Any other input is a refusal.
"""

import ctypes
import importlib.metadata
import importlib.util
import json
import sys

VERSION = "3.3.0"


class Reply(ctypes.Structure):  # pylint: disable=too-few-public-methods
    pass


Reply._fields_ = [("type", ctypes.c_int), ("integer", ctypes.c_longlong),
                  ("dval", ctypes.c_double), ("len", ctypes.c_size_t),
                  ("str", ctypes.c_void_p), ("vtype", ctypes.c_char * 4),
                  ("elements", ctypes.c_size_t), ("element", ctypes.POINTER(ctypes.POINTER(Reply)))]


class Reader(ctypes.Structure):  # pylint: disable=too-few-public-methods
    _fields_ = [("err", ctypes.c_int), ("errstr", ctypes.c_char * 128)]


def bundled():
    if importlib.metadata.version("hiredis") != VERSION:
        raise SystemExit("hiredis " + importlib.metadata.version("hiredis") + " is not " + VERSION)
    spec = importlib.util.find_spec("hiredis.hiredis")
    if spec is None or spec.origin is None:
        raise SystemExit("hiredis is not installed: pip install -r requirements.txt")
    return spec.origin


LIB = ctypes.CDLL(bundled())
LIB.redisReaderCreate.restype = ctypes.POINTER(Reader)
LIB.redisReaderFeed.argtypes = [ctypes.POINTER(Reader), ctypes.c_char_p, ctypes.c_size_t]
LIB.redisReaderGetReply.argtypes = [ctypes.POINTER(Reader), ctypes.POINTER(ctypes.c_void_p)]
LIB.redisReaderFree.argtypes = [ctypes.POINTER(Reader)]
LIB.freeReplyObject.argtypes = [ctypes.c_void_p]
LIB.redisFormatCommandArgv.restype = ctypes.c_longlong
LIB.redisFormatCommandArgv.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_int,
                                       ctypes.POINTER(ctypes.c_char_p),
                                       ctypes.POINTER(ctypes.c_size_t)]
LIB.redisFreeCommand.argtypes = [ctypes.c_void_p]

STRING, ARRAY, INTEGER, NIL, STATUS, ERROR, DOUBLE, BOOL, MAP, SET, ATTR, PUSH, BIGNUM, VERB = \
    range(1, 15)
AGGREGATES = {ARRAY: "*", MAP: "%", SET: "~", ATTR: "|", PUSH: ">"}


def text(r):
    return ctypes.string_at(r.str, r.len)


def describe(r):
    """A reply as JSON: ["+", hex], ["-", hex], [":", n], ["$", hex], ["_"], ["*", items],
    [",", text], ["#", b], ["(", text], ["=", format in hex, hex], ["%", [key, value] pairs],
    ["~", items], ["|", [key, value] pairs], [">", items]. Integers are strings."""
    t = r.type
    if t == STATUS:
        return ["+", text(r).hex()]
    if t == ERROR:
        return ["-", text(r).hex()]
    if t == INTEGER:
        return [":", str(r.integer)]
    if t == STRING:
        return ["$", text(r).hex()]
    if t == NIL:
        return ["_"]
    if t == DOUBLE:
        return [",", text(r).decode("latin-1")]
    if t == BOOL:
        return ["#", r.integer != 0]
    if t == BIGNUM:
        return ["(", text(r).decode("latin-1")]
    if t == VERB:
        return ["=", bytes(r.vtype)[:3].hex(), text(r).hex()]
    if t in AGGREGATES:
        items = [describe(r.element[i].contents) for i in range(r.elements)]
        if t in (MAP, ATTR):
            items = [[items[i], items[i + 1]] for i in range(0, len(items), 2)]
        return [AGGREGATES[t], items]
    raise SystemExit("unknown reply type " + str(t))


def replies(data):
    reader = LIB.redisReaderCreate()
    try:
        if LIB.redisReaderFeed(reader, data, len(data)) != 0:
            raise SystemExit("redisReaderFeed failed")
        out = []
        while True:
            reply = ctypes.c_void_p()
            if LIB.redisReaderGetReply(reader, ctypes.byref(reply)) != 0:
                return out, "error"
            if not reply.value:
                return out, "more"
            out.append(ctypes.cast(reply, ctypes.POINTER(Reply)).contents)
            out[-1] = (describe(out[-1]), out[-1])
            LIB.freeReplyObject(reply)
            out[-1] = out[-1][0]
    finally:
        LIB.redisReaderFree(reader)


def command(data):
    found, then = replies(data)
    if then != "more" or len(found) != 1 or found[0][0] != "*":
        raise ValueError("not one array")
    args = []
    for item in found[0][1]:
        if item[0] != "$":
            raise ValueError("not a bulk string")
        args.append(bytes.fromhex(item[1]))
    argv = (ctypes.c_char_p * len(args))(*args)
    lens = (ctypes.c_size_t * len(args))(*[len(a) for a in args])
    target = ctypes.c_void_p()
    n = LIB.redisFormatCommandArgv(ctypes.byref(target), len(args), argv, lens)
    if n < 0:
        raise ValueError("redisFormatCommandArgv failed")
    try:
        return ctypes.string_at(target, n).hex()
    finally:
        LIB.redisFreeCommand(target)


def answer(op, data):
    if op == "read":
        found, then = replies(data)
        return {"replies": found, "then": then}
    if op == "command":
        return command(data)
    raise SystemExit("unknown op " + op)


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            try:
                result = {"id": c["id"], "ok": True, "out": answer(c["op"], bytes.fromhex(c["in"]))}
            except SystemExit:
                raise
            except Exception:  # pylint: disable=broad-except
                result = {"id": c["id"], "ok": False}
            out.write(json.dumps(result) + "\n")


main()
