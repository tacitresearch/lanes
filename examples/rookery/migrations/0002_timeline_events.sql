-- What changes a timeline (`Rookery.feed`), numbered by each instance's fan-out; the rules tell
-- every instance listening on `timeline_events` that something was written or numbered.
CREATE TABLE timeline_events (seq bigint NOT NULL PRIMARY KEY, id bigint NOT NULL, body text COLLATE "C" NOT NULL);
CREATE TABLE timeline_events_staged (id bigint NOT NULL PRIMARY KEY, body text COLLATE "C" NOT NULL);
CREATE RULE timeline_events_notify AS ON INSERT TO timeline_events DO ALSO NOTIFY timeline_events;
CREATE RULE timeline_events_staged_notify AS ON INSERT TO timeline_events_staged DO ALSO NOTIFY timeline_events;
