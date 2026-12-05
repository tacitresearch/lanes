-- Drop retired timeline feed tables left by pre-live-route releases (#661).
DROP TABLE IF EXISTS timeline_events;
DROP TABLE IF EXISTS timeline_events_staged;
