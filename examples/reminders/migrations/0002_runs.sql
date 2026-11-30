-- The runs of each reminder (`Jobs.Queue.addRuns`), so that the table is as `Reminders.schema`
-- declares it.
ALTER TABLE reminders ADD COLUMN IF NOT EXISTS runs bigint NOT NULL DEFAULT 0;
