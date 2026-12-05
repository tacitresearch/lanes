# Redis

Status: **checked: model plus oracle**, for Redis 6 and later and for Valkey.

- **Protocol**: RESP3 and RESP2 (`Resp.lean`). `Value.encode` writes a value and
  `Command.encode` a command; `Value.read` reads a value from a buffer, says when more bytes are
  needed, and refuses past `Limits`: `depth_max`, `elements_max` and `bulk_max_bytes`. It does
  not bound the bytes it waits for: the connection does.
  `RespSound.lean` proves that the reader reads back what the encoder writes
  (`Redis.Value.read_encode`, `Redis.Value.read_encode_resp2`).
- **Connection**: `Conn.lean`, pure: `HELLO 3` with `AUTH` and `SELECT` from `Conn.Config`,
  subscriptions that wait for their confirmations or their refusal,
  replies matched to commands in order, at most `inflight_max` in flight, at most
  `buffer_max_bytes` of a reply not yet whole, pushes handed on, and every command in flight
  answered `unknown` when it closes (`ConnSound.lean`). The IO is `IO/Client.lean`: a socket, TLS when
  `Server.tls` names a trust, and a deadline on connecting and on each command.
- **Commands**: `Request.lean`: `GET`, `SET` with `EX`, `PX`, `NX` and `XX`, `DEL`, `INCRBY`,
  `EXPIRE` and `PEXPIRE`, `MGET`, `PUBLISH`, `PING`, and `countWindow`, a Lua script that counts a
  key up and gives it a time to live when it was not there, for rate limits. `Request.answer`
  names every shape of reply.
- **Pool and adapter**: `IO/Pool.lean`, on `Lanes/Lib/Pool.lean`'s policy, which sends only
  `Request`s; `Pool.handler` runs each `Rpc.Call` within its deadline, answers `unknown` when no
  reply came and an error when the call was refused unsent.
- **Pub/sub**: `Subscriber.lean`, pure, and `IO/Subscriber.lean`: a connection of its own,
  opened again after a delay that doubles while it fails. Each time it opens it says `opening`
  and subscribes, and once Redis confirms it says `gap`, since a message published while it was
  not subscribed is lost. A silent connection is asked with `PING` and closed if it does not
  answer. `Subscriber.start` gives a handle that stops it.
- **Tests**: `LanesTests/Redis/Client.lean`, pure and against a `redis-server` of its own
  (`Testing.Need.redis`).
- **Model**: `Model.lean`, of what Redis may answer the client's commands: a key may be evicted
  or its time to live pass at any moment, a write with no answer may land at any moment after,
  and with `failover` a key may hold any value it ever may have held. Pub/sub is the core's
  `Lanes/Outside/PubSub.lean`, and the core's `Lanes/Outside/Cache.lean` is a cache's shape.
- **Recorded runs**: `oracles/redis/run.sh` starts `redis-server` 7 or later (or
  `LANES_REDIS_SERVER`, such as `valkey-server`, which was run by hand), runs the client with faults and checks the runs against the models
  (`LanesTests/Redis/Oracle.lean`); `lake test` checks the records (`oracles/redis/redis.jsonl`,
  `oracles/redis/redis-pubsub.jsonl`) again. CI runs it nightly.
- **Oracle**: hiredis's C reader and command writer, the copy the hiredis wheel ships
  (`oracles/hiredis`), on generated inputs (`LanesTests/Redis/Resp.lean`).
