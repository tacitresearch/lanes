-- The runs of each charge (`Jobs.Queue.addRuns`), so that the tables are as `Shop.schema`
-- declares them.
ALTER TABLE charges ADD COLUMN IF NOT EXISTS runs bigint NOT NULL DEFAULT 0;
