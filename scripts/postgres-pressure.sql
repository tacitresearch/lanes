-- Run with psql during a load test. Each snapshot finishes before the next one.
SELECT clock_timestamp() AS sampled_at,
       current_setting('max_pred_locks_per_transaction') AS predicate_budget,
       count(*) FILTER (WHERE state = 'idle in transaction') AS idle_in_transaction,
       max(clock_timestamp() - xact_start) AS oldest_transaction,
       max(clock_timestamp() - state_change)
         FILTER (WHERE state = 'idle in transaction') AS longest_idle
FROM pg_stat_activity WHERE datname = current_database() AND pid <> pg_backend_pid();

SELECT relation::regclass AS relation, locktype, count(*) AS predicate_locks
FROM pg_locks
WHERE mode = 'SIReadLock' AND database = (SELECT oid FROM pg_database WHERE datname = current_database())
GROUP BY relation, locktype ORDER BY predicate_locks DESC;
