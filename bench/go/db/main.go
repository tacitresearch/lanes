// The Go baseline for a database-backed route: net/http and a pgx pool, each request one
// SERIALIZABLE transaction, tried again on a serialization failure as Lanes' driver tries
// (Lanes/Db/Retry.lean). GET /read/<k> reads connection k's row. GET /write/<k> reads that row
// and upserts it one higher. The table and the rows are those of LanesDb.lean, under another
// name. PostgreSQL is at LANES_POSTGRES=host:port, as scripts/postgres-test-server makes it.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"math/rand/v2"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/pgconn"
	"github.com/jackc/pgx/v5/pgxpool"
)

const (
	rows          = 1100000
	rowSpacing    = 1000
	attemptsMax   = 5
	backoffMs     = 10
	backoffMaxMs  = 200
	selectSQL     = `SELECT "value" FROM "go_bench_counts" WHERE "id" = $1`
	upsertSQL     = `INSERT INTO "go_bench_counts" ("id", "value") SELECT $1, $2 ON CONFLICT ("id") DO UPDATE SET "id" = EXCLUDED."id", "value" = EXCLUDED."value" RETURNING 1`
	beginSQL      = "BEGIN ISOLATION LEVEL SERIALIZABLE"
	beginReadSQL  = "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY"
	incSQL        = `UPDATE "go_bench_counts" SET "value" = "value" + $2 WHERE "id" = $1 RETURNING "value", current_setting('transaction_isolation')`
	serialization = "40001"
	deadlock      = "40P01"
)

var errConflict = errors.New("conflict")

// beginFor opens a read as READ ONLY, as Lanes' QueryM does.
func beginFor(write bool) string {
	if write {
		return beginSQL
	}
	return beginReadSQL
}

func conflict(err error) bool {
	var pg *pgconn.PgError
	return errors.As(err, &pg) && (pg.Code == serialization || pg.Code == deadlock)
}

// attempt runs one transaction: a round trip for BEGIN, one per statement, one for COMMIT.
func attempt(ctx context.Context, pool *pgxpool.Pool, row int64, write bool) (value int64, err error) {
	conn, err := pool.Acquire(ctx)
	if err != nil {
		return 0, err
	}
	defer conn.Release()
	if _, err = conn.Exec(ctx, beginFor(write)); err != nil {
		return 0, err
	}
	defer func() {
		if err != nil {
			conn.Exec(ctx, "ROLLBACK")
		}
	}()
	err = conn.QueryRow(ctx, selectSQL, row).Scan(&value)
	if err != nil && !errors.Is(err, pgx.ErrNoRows) {
		return 0, err
	}
	if write {
		value++
		if _, err = conn.Exec(ctx, upsertSQL, row, value); err != nil {
			return 0, err
		}
	}
	_, err = conn.Exec(ctx, "COMMIT")
	return value, err
}

// attemptPipelined is attempt in fewer round trips: BEGIN goes with the first statement, and
// COMMIT with the last one whose answer the next does not need.
func attemptPipelined(ctx context.Context, pool *pgxpool.Pool, row int64, write bool) (value int64, err error) {
	conn, err := pool.Acquire(ctx)
	if err != nil {
		return 0, err
	}
	defer conn.Release()
	first := &pgx.Batch{}
	first.Queue(beginFor(write))
	first.Queue(selectSQL, row).QueryRow(func(r pgx.Row) error {
		if err := r.Scan(&value); err != nil && !errors.Is(err, pgx.ErrNoRows) {
			return err
		}
		return nil
	})
	if !write {
		first.Queue("COMMIT")
		return value, conn.SendBatch(ctx, first).Close()
	}
	if err = conn.SendBatch(ctx, first).Close(); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	value++
	second := &pgx.Batch{}
	second.Queue(upsertSQL, row, value)
	second.Queue("COMMIT")
	if err = conn.SendBatch(ctx, second).Close(); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	return value, nil
}

// attemptBeginThen is attempt with BEGIN sent with the first statement, as Lanes' driver sends
// it: one round trip fewer, and COMMIT alone.
func attemptBeginThen(ctx context.Context, pool *pgxpool.Pool, row int64, write bool) (value int64, err error) {
	conn, err := pool.Acquire(ctx)
	if err != nil {
		return 0, err
	}
	defer conn.Release()
	first := &pgx.Batch{}
	first.Queue(beginFor(write))
	first.Queue(selectSQL, row).QueryRow(func(r pgx.Row) error {
		if err := r.Scan(&value); err != nil && !errors.Is(err, pgx.ErrNoRows) {
			return err
		}
		return nil
	})
	if err = conn.SendBatch(ctx, first).Close(); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	if write {
		value++
		if _, err = conn.Exec(ctx, upsertSQL, row, value); err != nil {
			conn.Exec(ctx, "ROLLBACK")
			return 0, err
		}
	}
	if _, err = conn.Exec(ctx, "COMMIT"); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	return value, nil
}

// hotAttempt adds n to row's value, as attemptBeginThen writes, and answers the new value.
func hotAttempt(ctx context.Context, pool *pgxpool.Pool, row, n int64) (value int64, err error) {
	conn, err := pool.Acquire(ctx)
	if err != nil {
		return 0, err
	}
	defer conn.Release()
	first := &pgx.Batch{}
	first.Queue(beginSQL)
	first.Queue(selectSQL, row).QueryRow(func(r pgx.Row) error {
		if err := r.Scan(&value); err != nil && !errors.Is(err, pgx.ErrNoRows) {
			return err
		}
		return nil
	})
	if err = conn.SendBatch(ctx, first).Close(); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	value += n
	if _, err = conn.Exec(ctx, upsertSQL, row, value); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	if _, err = conn.Exec(ctx, "COMMIT"); err != nil {
		conn.Exec(ctx, "ROLLBACK")
		return 0, err
	}
	return value, nil
}

// incAttempt adds n to row's value in one statement, its own transaction, which the
// session's default isolation makes SERIALIZABLE; it fails unless the reply says so.
func incAttempt(ctx context.Context, pool *pgxpool.Pool, row, n int64) (value int64, err error) {
	var isolation string
	err = pool.QueryRow(ctx, incSQL, row, n).Scan(&value, &isolation)
	if err == nil && isolation != "serializable" {
		return 0, fmt.Errorf("isolation %s", isolation)
	}
	return value, err
}

type hotFunc func(context.Context, *pgxpool.Pool, int64, int64) (int64, error)

func hotCall(ctx context.Context, pool *pgxpool.Pool, run hotFunc, row, n int64) (int64, error) {
	for i := 0; i < attemptsMax; i++ {
		value, err := run(ctx, pool, row, n)
		if err == nil {
			return value, nil
		}
		if !conflict(err) {
			return 0, err
		}
		full := min(backoffMaxMs, backoffMs<<i)
		time.Sleep(time.Duration(full/2+rand.IntN(full/2+1)) * time.Millisecond)
	}
	return 0, errConflict
}

type answer struct {
	value int64
	err   error
}

// lanes runs one call a key at a time; the requests queued behind it, up to batchMax, go in
// the next call as one addition.
type lanes struct {
	mu       sync.Mutex
	queues   map[int64][]chan answer
	batchMax int
}

func (l *lanes) call(ctx context.Context, pool *pgxpool.Pool, run hotFunc, row int64) (int64, error) {
	reply := make(chan answer, 1)
	l.mu.Lock()
	queue, running := l.queues[row]
	if running {
		l.queues[row] = append(queue, reply)
	} else {
		l.queues[row] = []chan answer{}
	}
	l.mu.Unlock()
	if !running {
		go l.drive(ctx, pool, run, row, []chan answer{reply})
	}
	a := <-reply
	return a.value, a.err
}

func (l *lanes) drive(ctx context.Context, pool *pgxpool.Pool, run hotFunc, row int64, batch []chan answer) {
	for len(batch) > 0 {
		n := int64(len(batch))
		last, err := hotCall(context.Background(), pool, run, row, n)
		for i, reply := range batch {
			reply <- answer{last - (n - 1 - int64(i)), err}
		}
		l.mu.Lock()
		queue := l.queues[row]
		take := min(len(queue), l.batchMax)
		batch = queue[:take:take]
		if take == 0 {
			delete(l.queues, row)
		} else {
			l.queues[row] = queue[take:]
		}
		l.mu.Unlock()
	}
}

type attemptFunc func(context.Context, *pgxpool.Pool, int64, bool) (int64, error)

func call(ctx context.Context, pool *pgxpool.Pool, run attemptFunc, row int64, write bool) (int64, error) {
	for n := 0; n < attemptsMax; n++ {
		value, err := run(ctx, pool, row, write)
		if err == nil {
			return value, nil
		}
		if !conflict(err) {
			return 0, err
		}
		full := min(backoffMaxMs, backoffMs<<n)
		time.Sleep(time.Duration(full/2+rand.IntN(full/2+1)) * time.Millisecond)
	}
	return 0, errConflict
}

func main() {
	port := flag.Int("port", 8095, "port on 127.0.0.1")
	poolMax := flag.Int("pool", 64, "connections to PostgreSQL, at most")
	mode := flag.String("mode", "cache", "cache: a prepared statement per connection, as Lanes' driver keeps; exec: parse each statement at each use")
	pipeline := flag.Bool("pipeline", false, "BEGIN with the first statement and COMMIT with the last")
	beginThen := flag.Bool("begin", false, "BEGIN with the first statement, as Lanes' driver sends it")
	hotInc := flag.Bool("inc", false, "/hot/: one UPDATE statement, its own SERIALIZABLE transaction")
	hotBatch := flag.Int("batch", 0, "/hot/: a lane a key, with up to this many queued requests in one call; 0 is no lane")
	flag.Parse()
	address := os.Getenv("LANES_POSTGRES")
	if address == "" {
		fmt.Fprintln(os.Stderr, "set LANES_POSTGRES=host:port")
		os.Exit(1)
	}
	cfg, err := pgxpool.ParseConfig("postgres://lanes_trust@" + address + "/lanes_test?sslmode=disable")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	cfg.MaxConns = int32(*poolMax)
	switch *mode {
	case "cache":
		cfg.ConnConfig.DefaultQueryExecMode = pgx.QueryExecModeCacheStatement
	case "exec":
		cfg.ConnConfig.DefaultQueryExecMode = pgx.QueryExecModeExec
	default:
		fmt.Fprintln(os.Stderr, "-mode is cache or exec")
		os.Exit(2)
	}
	ctx := context.Background()
	pool, err := pgxpool.NewWithConfig(ctx, cfg)
	if err == nil {
		_, err = pool.Exec(ctx, `CREATE TABLE IF NOT EXISTS go_bench_counts (id bigint NOT NULL PRIMARY KEY, value bigint NOT NULL)`)
	}
	if err == nil {
		_, err = pool.Exec(ctx, `INSERT INTO go_bench_counts SELECT n, 0 FROM generate_series(0, $1::bigint - 1) AS n ON CONFLICT DO NOTHING`, rows)
	}
	if err == nil {
		_, err = pool.Exec(ctx, `ANALYZE go_bench_counts`)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	run := attemptFunc(attempt)
	if *pipeline {
		run = attemptPipelined
	}
	if *beginThen {
		run = attemptBeginThen
	}
	route := func(prefix string, write bool) {
		http.HandleFunc(prefix, func(w http.ResponseWriter, r *http.Request) {
			connection, err := strconv.ParseInt(strings.TrimPrefix(r.URL.Path, prefix), 10, 32)
			if err != nil {
				http.NotFound(w, r)
				return
			}
			value, err := call(r.Context(), pool, run, rowSpacing*connection, write)
			w.Header().Set("Content-Type", "text/plain; charset=utf-8")
			if err != nil {
				w.WriteHeader(http.StatusServiceUnavailable)
				fmt.Fprintln(w, "failed")
				return
			}
			fmt.Fprintln(w, value)
		})
	}
	if *hotInc {
		if _, err := pool.Exec(ctx, `ALTER ROLE CURRENT_USER SET default_transaction_isolation TO 'serializable'`); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		pool.Reset()
	}
	hot := hotFunc(hotAttempt)
	if *hotInc {
		hot = incAttempt
	}
	lane := &lanes{queues: map[int64][]chan answer{}, batchMax: max(*hotBatch, 1)}
	http.HandleFunc("/hot/", func(w http.ResponseWriter, r *http.Request) {
		key, err := strconv.ParseInt(strings.TrimPrefix(r.URL.Path, "/hot/"), 10, 32)
		if err != nil {
			http.NotFound(w, r)
			return
		}
		var value int64
		if *hotBatch > 0 {
			value, err = lane.call(r.Context(), pool, hot, rowSpacing*key)
		} else {
			value, err = hotCall(r.Context(), pool, hot, rowSpacing*key, 1)
		}
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		if err != nil {
			w.WriteHeader(http.StatusServiceUnavailable)
			fmt.Fprintln(w, "failed")
			return
		}
		fmt.Fprintln(w, value)
	})
	route("/read/", false)
	route("/write/", true)
	fmt.Printf("listening on %d\n", *port)
	if err := http.ListenAndServe(fmt.Sprintf("127.0.0.1:%d", *port), nil); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
