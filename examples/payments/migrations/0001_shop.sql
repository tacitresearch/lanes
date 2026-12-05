-- The shop's tables: the orders, the outbox of their charges (a jobs table, `Lanes/Db/Jobs.lean`,
-- as it was before `runs`) and the customers' idempotency keys.
CREATE TABLE orders (
  id bigint NOT NULL PRIMARY KEY,
  amount bigint NOT NULL,
  status text COLLATE "C" NOT NULL
);
CREATE TABLE charges (
  id bigint NOT NULL PRIMARY KEY,
  key text COLLATE "C" NOT NULL,
  work text COLLATE "C" NOT NULL,
  due_ms bigint NOT NULL,
  status bigint NOT NULL,
  attempts bigint NOT NULL,
  lease bigint NOT NULL,
  every_ms bigint NOT NULL,
  note text COLLATE "C" NOT NULL,
  created_at_ms bigint NOT NULL
);
CREATE UNIQUE INDEX charges_by_key ON charges (key);
CREATE INDEX charges_by_due ON charges (status, due_ms, id);
CREATE TABLE placed (
  key text COLLATE "C" NOT NULL PRIMARY KEY,
  answer text COLLATE "C" NOT NULL,
  created_at_ms bigint NOT NULL
);
CREATE INDEX placed_by_created ON placed (created_at_ms);
-- The charges' ids (`Shop.Serve.ids`). Each instance takes 1024 at a time.
CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;
