# Redis

Status: **client only**, for Redis 6 and later and for Valkey. So far it is the protocol; the
client, the models and their recorded runs are issue #371.

- **Protocol**: RESP3 and RESP2 (`Resp.lean`). `Value.encode` writes a value and
  `Command.encode` a command; `Value.read` reads a value from a buffer, says when more bytes are
  needed, and refuses past `Limits`: `depth_max`, `elements_max` and `bulk_max_bytes`.
  `RespSound.lean` proves that the reader reads back what the encoder writes
  (`Redis.Value.read_encode`, `Redis.Value.read_encode_resp2`).
- **Oracle**: hiredis's C reader and command writer, the copy the hiredis wheel ships
  (`oracles/hiredis`), on generated inputs (`Tests/Redis/Resp.lean`).
