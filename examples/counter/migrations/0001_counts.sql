-- The counters, as `Counter.schema` declares them. Run once, at the start, by
-- `Postgres.Database` (`Typed.prepare`), which then refuses to start if the table is not the declared one.
CREATE TABLE counts (
  name text COLLATE "C" NOT NULL PRIMARY KEY,
  value bigint NOT NULL
);
