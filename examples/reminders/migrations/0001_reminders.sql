-- The reminders, a jobs table as `Reminders.schema` declares it (`Lanes/Db/Jobs.lean`).
CREATE TABLE reminders (
  id bigint NOT NULL PRIMARY KEY,
  key text COLLATE "C" NOT NULL,
  work text COLLATE "C" NOT NULL,
  due_ms bigint NOT NULL,
  status bigint NOT NULL,
  attempts bigint NOT NULL,
  lease bigint NOT NULL,
  every_ms bigint NOT NULL,
  note text COLLATE "C" NOT NULL,
  runs bigint NOT NULL
);
CREATE UNIQUE INDEX reminders_by_key ON reminders (key);
CREATE INDEX reminders_by_due ON reminders (status, due_ms, id);
-- The reminders' ids (`Reminders.Serve.ids`). Each instance takes 1024 at a time.
CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;
