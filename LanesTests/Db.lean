/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Db.Model
import Lanes.Services.Postgres

/-!
The typed store without a server: what the operations mean on small tables (`Op.apply`), the SQL
they are sent as (`Postgres.Sql.statement`, `Postgres.Sql.create`), what a reply means
(`Postgres.Sql.classify`, `Postgres.Sql.committed`), when the driver tries again
(`Retry.next`), what the driver counts of a call (`Db.Tallies`), and the runs the
model allows and refuses (`Db.State.run`): a lost `COMMIT`
that took effect or not, or takes effect later; a failed call that never does; an answer that
no order of the calls gives; a call taking effect at any of the model's contexts; and the supply
of ids (`Ids.Supply`) with its sequence's SQL. `LanesTests/Oracle/Service/Db.lean` compares the same
with PostgreSQL.
-/

namespace LanesTests.Db

open Lanes.Db

def kv : Table :=
  { name := "kv", key := 1,
    columns := [{ name := "k", ty := .int }, { name := "v", ty := .text }, { name := "n", ty := .int, nullable := true }],
    indexes := [{ name := "by_v", columns := [1], unique := true }] }

def row (k : Int64) (v : String) (n : Option Int64 := none) : Row :=
  [.int k, .text v, (n.map Value.int).getD .null]

/-- Apply operations in order, from the empty table; the answers, rendered. -/
def answers (ops : List Op) : List String :=
  let step := fun (acc : List String × Db) (o : Op) =>
    match o.apply acc.2 with
    | .ok (r, db) =>
      let shown := match o, r with
        | .get .., (r : Option Row) | .getForUpdate .., (r : Option Row) => s!"{repr r}"
        | .scan _, (rs : List Row) | .scanCols .., (rs : List Row) => s!"{repr rs}"
        | .count _, (n : Nat) => s!"{n}"
        | .insert .., (b : Bool) | .update .., (b : Bool) | .upsert .., (b : Bool) | .delete .., (b : Bool) => s!"{b}"
      (acc.1 ++ [shown], db)
    | .error _ => (acc.1 ++ ["error"], acc.2)
  (ops.foldl step ([], Db.empty [kv])).1

def scanAll (order : Order := .asc) (limit : Nat := 10) : Op := .scan { table := kv, order, limit }

def meaningTests : List (String × Bool) :=
  let writes := [Op.insert kv (row 2 "b"), .insert kv (row 1 "a" (some 5)), .insert kv (row 2 "c"),
    .insert kv (row 3 "a"), .update kv (row 4 "d"), .update kv (row 2 "a"), .upsert kv (row 3 "c"),
    .upsert kv (row 2 "bb"), scanAll, scanAll .desc 2, .delete kv [.int 9], .delete kv [.int 1],
    .get kv [.int 1], .get kv [.int 2]]
  let got := answers writes
  let one (key : Nat) : Lanes.Db.Table := { name := "t", columns := [{ name := "k", ty := .int }], key }
  [ ("typed store: a name of 1 to 63 bytes, and a key of 1 column to every column",
      Lanes.Db.identifier (String.ofList (List.replicate 63 'a'))
        && !Lanes.Db.identifier (String.ofList (List.replicate 64 'a')) && !Lanes.Db.identifier ""
        && (one 1).valid && !(one 0).valid && !(one 2).valid),
    ("typed store: an insert of a key taken, or of a unique value taken, does nothing",
      got.take 4 == ["true", "true", "false", "false"]),
    ("typed store: an update of a missing key, or onto a unique value taken, does nothing",
      (got.drop 4).take 2 == ["false", "false"]),
    ("typed store: an upsert inserts or replaces",
      (got.drop 6).take 2 == ["true", "true"]),
    ("typed store: a scan is in key order, and in reverse with a limit",
      (got.drop 8).take 2 == [s!"{repr [row 1 "a" (some 5), row 2 "bb", row 3 "c"]}", s!"{repr [row 3 "c", row 2 "bb"]}"]),
    ("typed store: a delete says whether there was a row, and a get finds it or not",
      got.drop 10 == ["false", "true", "none", s!"{repr (some (row 2 "bb"))}"]),
    ("typed store: a value of the wrong type, a NULL key, NUL in text and a limit too large are errors",
      answers [.insert kv [.text "x", .text "a", .null], .insert kv [.null, .text "a", .null],
        .insert kv (row 1 "a\x00"), scanAll (limit := Scan.limit_max + 1)] == ["error", "error", "error", "error"]),
    ("typed store: a scan by an index, with equality and a range",
      (answers [.insert kv (row 1 "b"), .insert kv (row 2 "a"), .insert kv (row 3 "c"),
        .scan { table := kv, index := kv.indexes[0]?, lower := some { value := .text "a", inclusive := false }, limit := 5 }]).getLast?
        == some s!"{repr [row 1 "b", row 3 "c"]}"),
    ("typed store: a scan by an index its table does not declare is an error",
      let byN : Index := { name := "by_n", columns := [2] }
      let nowhere : Index := { name := "by_w", columns := [7] }
      let other : Table := { kv with name := "other", indexes := [byN] }
      answers [.insert kv (row 1 "a"),
        .scan { table := kv, index := some byN, upper := some { value := .int 5 }, limit := 5 },
        .scan { table := kv, index := some nowhere, limit := 5 },
        .scan { table := kv, index := other.indexes[0]?, limit := 5 },
        .scan { table := kv, index := kv.indexes[0]?, limit := 5 }]
        == ["true", "error", "error", "error", s!"{repr [row 1 "a"]}"])
    , ("typed store: Table.admits bounds row wire bytes (text and hex-encoded bytes) at Table.rowBytes_max",
        let textTbl : Table :=
          { name := "texts", key := 1,
            columns := [{ name := "k", ty := .int }, { name := "body", ty := .text }] }
        let bytesTbl : Table :=
          { name := "blobs", key := 1,
            columns := [{ name := "k", ty := .int }, { name := "body", ty := .bytes }] }
        let okText : Row := [.int 1, .text (String.ofList (List.replicate (Table.rowBytes_max - 52) 'a'))]
        let bigText : Row := [.int 1, .text (String.ofList (List.replicate (Table.rowBytes_max - 51) 'a'))]
        let okBytes : Row := [.int 1, .bytes ⟨Array.replicate ((Table.rowBytes_max - 54) / 2) 0⟩]
        let bigBytes : Row := [.int 1, .bytes ⟨Array.replicate ((Table.rowBytes_max - 54) / 2 + 1) 0⟩]
        textTbl.admits okText && !textTbl.admits bigText
          && bytesTbl.admits okBytes && !bytesTbl.admits bigBytes
          && !Op.valid (.insert bytesTbl bigBytes) && !Op.valid (.update bytesTbl bigBytes)
          && !Op.valid (.upsert bytesTbl bigBytes)
          && ((Op.insert textTbl bigText).apply (Db.empty [textTbl]) matches .error _))
    , ("typed store: Table.admits bounds primary key, composite key, and secondary index bytes at Table.indexBytes_max",
        let pkText : Table :=
          { name := "pk_t", key := 1,
            columns := [{ name := "k", ty := .text }, { name := "v", ty := .int }] }
        let pkBytes : Table :=
          { name := "pk_b", key := 1,
            columns := [{ name := "k", ty := .bytes }, { name := "v", ty := .int }] }
        let comp : Table :=
          { name := "comp", key := 2,
            columns := [{ name := "a", ty := .text }, { name := "b", ty := .text }] }
        let plainIdx : Table :=
          { name := "idx", key := 1,
            columns := [{ name := "k", ty := .int }, { name := "v", ty := .text }],
            indexes := [{ name := "by_v", columns := [1], unique := false }] }
        let s2692 := String.ofList (List.replicate 2692 'a')
        let s2693 := String.ofList (List.replicate 2693 'a')
        let b2692 : ByteArray := ⟨Array.replicate 2692 0x5a⟩
        let b2693 : ByteArray := ⟨Array.replicate 2693 0x5a⟩
        let s1000 := String.ofList (List.replicate 1000 'a')
        let s1684 := String.ofList (List.replicate 1684 'b')
        let s1685 := String.ofList (List.replicate 1685 'b')
        pkText.admits [.text s2692, .int 1] && !pkText.admits [.text s2693, .int 1]
          && pkBytes.admits [.bytes b2692, .int 1] && !pkBytes.admits [.bytes b2693, .int 1]
          && comp.admits [.text s1000, .text s1684] && !comp.admits [.text s1000, .text s1685]
          && kv.admits (row 1 s2692) && !kv.admits (row 1 s2693)
          && plainIdx.admits [.int 1, .text s2692] && !plainIdx.admits [.int 1, .text s2693]
          && answers [.insert kv (row 1 s2693), .update kv (row 1 s2693), .upsert kv (row 1 s2693)]
            == ["error", "error", "error"]
          && pkText.admitsKey [.text s2693]
          && !pkText.admitsKey [.text (String.ofList (List.replicate Table.rowBytes_max 'a'))]
          && !Scan.valid { table := pkText, eq := [.text (String.ofList (List.replicate Table.rowBytes_max 'a'))], limit := 1 }) ]

def sqlTests : List (String × Bool) :=
  let ins := Lanes.Postgres.Sql.statement (.insert kv (row 1 "a" (some (-5))))
  let upd := Lanes.Postgres.Sql.statement (.update kv (row 1 "a"))
  let scan := Lanes.Postgres.Sql.statement (.scan { table := kv, eq := [.int 1], order := .desc, limit := 3 })
  [ ("typed store sql: an insert reads that its key and its unique values are free", ins.sql ==
      "INSERT INTO \"kv\" (\"k\", \"v\", \"n\") SELECT $1::bigint, $2::text, $3::bigint WHERE NOT EXISTS (SELECT 1 FROM \"kv\" WHERE \"k\" = $4::bigint) AND NOT EXISTS (SELECT 1 FROM \"kv\" AS o WHERE NOT (o.\"k\" = $5::bigint) AND ((o.\"v\" = $6::text))) RETURNING 1"
      && ins.params == [some "1", some "a", some "-5", some "1", some "1", some "a"]),
    ("typed store sql: an update checks the unique index unless its row has the value already", upd.sql ==
      "UPDATE \"kv\" SET \"v\" = $1::text, \"n\" = $2::bigint WHERE \"k\" = $3::bigint AND ((\"v\" = $4::text) OR NOT EXISTS (SELECT 1 FROM \"kv\" AS o WHERE NOT (o.\"k\" = $5::bigint) AND (o.\"v\" = $6::text))) RETURNING 1"
      && upd.params == [some "a", none, some "1", some "a", some "1", some "a"]),
    ("typed store sql: a scan's reply of as many rows as its limit is read, and of more is not one",
      let s : Scan := { table := kv, limit := 2 }
      let r (n : Nat) : Lanes.Postgres.Rows := { rows := (List.range n).map fun i => [some (toString i), some s!"v{i}", none] }
      (Lanes.Postgres.Sql.answer (.scan s) (r 2)).isSome && (Lanes.Postgres.Sql.answer (.scan s) (r 3)).isNone),
    ("typed store sql: a get's reply of no row is none, of one its row, and of more is not one; a write's of none is false, of one true, and of more is not one",
      let r (n : Nat) : Lanes.Postgres.Rows := { rows := (List.range n).map fun i => [some (toString i), some s!"v{i}", none] }
      let get (n : Nat) : Option (Option Row) := Lanes.Postgres.Sql.answer (.get kv [.int 0]) (r n)
      let wrote (n : Nat) : List (Option Bool) :=
        [Lanes.Postgres.Sql.answer (.insert kv (row 1 "a")) (r n), Lanes.Postgres.Sql.answer (.update kv (row 1 "a")) (r n),
          Lanes.Postgres.Sql.answer (.upsert kv (row 1 "a")) (r n), Lanes.Postgres.Sql.answer (.delete kv [.int 1]) (r n)]
      get 0 == some none && (get 1).any Option.isSome && (get 2).isNone
        && (wrote 0).all (· == some false) && (wrote 1).all (· == some true) && (wrote 2).all Option.isNone),
    ("typed store sql: a scan parameterizes LIMIT so varying limits share prepared statements",
      let scan50 := Lanes.Postgres.Sql.statement (.scan { table := kv, eq := [.int 1], order := .desc, limit := 50 })
      scan.sql ==
        "SELECT \"k\", \"v\", \"n\" FROM \"kv\" WHERE \"k\" = $1::bigint ORDER BY \"k\" DESC NULLS LAST, \"k\" DESC NULLS LAST LIMIT $2::bigint"
        && scan.params == [some "1", some "3"]
        && scan50.sql == scan.sql && scan50.params == [some "1", some "50"]),
    ("typed store sql: the table and its index", (Lanes.Postgres.Sql.create kv).map (·.sql) ==
      ["CREATE TABLE \"kv\" (\"k\" bigint NOT NULL, \"v\" text COLLATE \"C\" NOT NULL, \"n\" bigint, PRIMARY KEY (\"k\"))",
       "CREATE UNIQUE INDEX \"kv_by_v\" ON \"kv\" (\"v\")"]),
    ("typed store sql: bytes and booleans in text, and back",
      Lanes.Postgres.Sql.param (.bytes ⟨#[0, 255]⟩) == some "\\x00ff"
        && Lanes.Postgres.Sql.decode { name := "b", ty := .bytes } (some "\\x00ff") == some (.bytes ⟨#[0, 255]⟩)
        && Lanes.Postgres.Sql.decode { name := "f", ty := .bool } (some "t") == some (.bool true)
        && Lanes.Postgres.Sql.decode { name := "i", ty := .int } (some "9223372036854775808") == none),
    ("typed store migrations: a file's statements split on ; outside comments and literals",
      Lanes.Db.MigrationText.statements "-- kv\nCREATE TABLE kv (\n  k bigint\n); -- trailing\n\nCREATE INDEX i ON kv (k); SELECT 'a;b', $$c;d$$;\n"
        == ["CREATE TABLE kv (\n  k bigint\n);", "CREATE INDEX i ON kv (k);", "SELECT 'a;b', $$c;d$$;"]),
    ("typed store migrations: empty ;; statements are skipped and E'...' backslash escapes do not split",
      Lanes.Db.MigrationText.statements "; SELECT 1;; -- c\n; SELECT E'it\\'s;still\\\\'; SELECT e'doubled''q;ok';"
        == ["SELECT 1;", "SELECT E'it\\'s;still\\\\';", "SELECT e'doubled''q;ok';"]),
    ("typed store retry: backoff_ms caps exponent shift for huge attempt counts",
      Retry.backoff_ms 10 60000 1000000000 0 == 30000
        && Retry.backoff_ms 10 60000 1000000000 99999 ≤ 60000),
    ("typed store jobs: listDue lists valid due ids even when a row has an undecodable payload",
      let q : Lanes.Db.Jobs.Queue Int64 := { name := "jobs", payload := .int64 }
      let badRow : Row :=
        [.int 1, .text "bad", .text "not-an-int", .int 0, .int 0, .int 0, .int 0, .int 0, .text "", .int 0, .int 0]
      let goodRow : Row :=
        q.toRow { id := 2, key := "good", work := 42, due_ms := 0, status := .pending,
                  attempts := 0, lease := 0, every_ms := 0 }
      let db : Lanes.Db.Db := { tables := [("jobs", [badRow, goodRow])] }
      match (q.listDue 10 10).run db with | .ok ids => ids == [1, 2] | .error _ => false),
    ("typed store migrations: the catalog the schema expects agrees with it, and a column missing is named",
      Lanes.Postgres.Sql.catalogDiff [kv] (Lanes.Postgres.Sql.expectedColumns [kv]) (Lanes.Postgres.Sql.expectedKeys [kv]) == []
        && Lanes.Postgres.Sql.catalogDiff [kv] ((Lanes.Postgres.Sql.expectedColumns [kv]).take 2) (Lanes.Postgres.Sql.expectedKeys [kv])
          == ["column missing: kv, n, bigint, YES, NULL, NULL"]) ]

def blobs : Table :=
  { name := "blobs", key := 1, columns := [{ name := "k", ty := .int }, { name := "body", ty := .bytes }] }

def retryTests : List (String × Bool) :=
  let fields (code : String) : List Lanes.Postgres.Field := [{ code := 'C'.toNat.toUInt8, value := code }]
  [ ("typed store retry: serialization failures, deadlocks and unique violations are conflicts, other errors are not",
      Lanes.Postgres.Sql.classify (.error (fields "40001")) == .conflict
        && Lanes.Postgres.Sql.classify (.error (fields "40P01")) == .conflict
        && Lanes.Postgres.Sql.classify (.error (fields "23505")) == .conflict
        && Lanes.Postgres.Sql.classify (.error (fields "22012")) == .error "22012"),
    ("typed store sql: a statement sent alone succeeded only on rows; every other reply is reported",
      let rows : Lanes.Postgres.Rows := { rows := [[some "1"]] }
      Lanes.Postgres.Sql.rowsOf (.rows rows) == some rows
        && ([.error (fields "40001"), .error (fields "08006"), .error (fields "42P01"), .committed,
            .rolledBack, .tooLarge, .refused .notReady, .refused .busy, .refused .invalid,
            .stale [], .unknown] : List Lanes.Postgres.Reply).all (Lanes.Postgres.Sql.rowsOf · == none)),
    ("typed store retry: a COMMIT whose reply is lost is unknown",
      Lanes.Postgres.Sql.committed () .unknown == .unknown
        && Lanes.Postgres.Sql.committed () (.error (fields "40001")) == .conflict),
    ("typed store retry: a statement past message_max is refused unsent, and is the error 54000: rolled back, not tried again",
      let big : Op := .insert blobs [.int 1, .bytes ⟨Array.replicate 200 0⟩]
      let request := Lanes.Postgres.Request.statement (Lanes.Postgres.Sql.statement big)
      let refused := (Lanes.Postgres.Conn.submit { user := "u", database := "d", message_max := 256 } 1 request { phase := .ready }).2
      big.valid && refused == [.reply 1 (.refused .invalid)]
        && (match Lanes.Postgres.Sql.reply (A := Unit) big (.refused .invalid) with
          | .error stop => stop == .error "54000"
          | .ok _ => false)
        && Retry.next (A := Unit) 5 0 (.error "54000") == some (.failed (.error "54000"))),
    ("typed store retry: a reply past the connection's bounds is the error 54000; a request not sent for another reason is dropped",
      Lanes.Postgres.Sql.classify .tooLarge == .error "54000"
        && Lanes.Postgres.Sql.classify (.refused .notReady) == .dropped
        && Lanes.Postgres.Sql.classify (.refused .busy) == .dropped
        && Lanes.Postgres.Sql.classify .unknown == .dropped),
    ("typed store retry: a server that cannot serve now (classes 08 and 53, 57P01 to 57P03) drops the attempt; a query canceled is an error",
      ["08000", "08006", "08P01", "53000", "53100", "53200", "53300", "57P01", "57P02", "57P03"].all
          (fun code => Lanes.Postgres.Sql.classify (.error (fields code)) == .dropped)
        && ["57014", "57000", "57P04", "58000", "54000", "0A000", "42P01", ""].all
          (fun code => Lanes.Postgres.Sql.classify (.error (fields code)) == .error code)),
    ("typed store retry: after COMMIT was sent, a server that cannot serve now is unknown, never tried again",
      ["08006", "53100", "57P01", "57P02", "57P03"].all (fun code =>
          Lanes.Postgres.Sql.committed () (.error (fields code)) == .unknown)
        && Retry.next (A := Unit) 5 0 .unknown == some .unknown
        && Lanes.Postgres.Sql.committed () (.error (fields "22012")) == .error "22012"
        && Lanes.Postgres.Sql.committed () (.refused .notReady) == .dropped),
    ("typed store retry: a conflict is tried again until the last attempt, a lost COMMIT never",
      Retry.next (A := Unit) 3 0 .conflict == none && Retry.next (A := Unit) 3 2 .conflict == some (.failed .conflict)
        && Retry.next (A := Unit) 3 0 .unknown == some .unknown && Retry.next (A := Unit) 3 1 .dropped == none) ]

/-! ## The counts -/

/-- A kind named `other` is counted under `other`, never under a name of its own. -/
def overflowNamed : Bool :=
  !(({} : Lanes.Db.Tallies 2).named Lanes.Db.overflow) && (({} : Lanes.Db.Tallies 2).named "add")

open Lanes.Db (Tallies) in
/-- What the driver tells the counts of a call of `kind` whose attempts ended so: that it began,
each attempt, and the result `Retry.loop` gives. -/
def counted {kinds_max : Nat} (kind : String) (attempts_max : Nat) (attempts : List (Attempt Unit))
    (t : Tallies kinds_max) : Tallies kinds_max :=
  (attempts.foldl (fun t a => t.count kind (·.attempted a)) (t.count kind (·.called))).count kind
    (·.ended (Retry.loop attempts_max 0 attempts))

def countTests : List (String × Bool) :=
  let t := ({} : Lanes.Db.Tallies 2)
    |> counted "add" 3 [.conflict, .conflict, .committed ()]
    |> counted "add" 3 [.conflict, .conflict, .conflict]
    |> counted "list" 2 [.dropped, .dropped]
    |> counted "list" 2 [.aborted "no"]
    |> counted "list" 2 [.error "22012"]
    |> counted "list" 2 [.unknown]
    |> counted "third" 2 [.committed ()]
    |> counted "other" 2 [.committed ()]
  let page := Lanes.Metrics.render t.families
  [ ("typed store counts: a call, its attempts, their conflicts and its outcome are counted under its kind",
      t.get "add" == { calls := 2, attempts := 6, conflicts := 5, committed := 1, conflicted := 1 }),
    ("typed store counts: each way a call ends is an outcome of its own",
      t.get "list" == { calls := 4, attempts := 5, unavailable := 1, aborted := 1, errors := 1, unknown := 1 }),
    ("typed store counts: a call of a kind past kinds_max, or of a kind named other, is counted under other",
      t.kinds.map (·.1) == ["add", "list"] && t.get "third" == {}
        && t.get "other" == { calls := 2, attempts := 2, committed := 2 }),
    ("typed store counts: with no kind to spare every call is counted under other",
      (({} : Lanes.Db.Tallies 0) |> counted "add" 1 [.committed ()]).all
        == [("other", { calls := 1, attempts := 1, committed := 1 })]),
    ("typed store counts: a kind named other is not a name of its own, even with room for one",
      overflowNamed),
    ("typed store counts: the page labels each count with its kind, and a call's end with its outcome",
      page.contains "lanes_store_calls_total{kind=\"add\"} 2\n"
        && page.contains "lanes_store_attempts_total{kind=\"add\"} 6\n"
        && page.contains "lanes_store_conflicts_total{kind=\"add\"} 5\n"
        && page.contains "lanes_store_conflicts_total{kind=\"list\"} 0\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"add\",outcome=\"committed\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"add\",outcome=\"conflict\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"list\",outcome=\"unavailable\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"list\",outcome=\"aborted\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"list\",outcome=\"error\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"list\",outcome=\"unknown\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"other\",outcome=\"committed\"} 2\n") ]

/-! ## The model -/

/-- A counter: each call adds one to row 0, and answers the value it read. -/
def counter : Table := { name := "counter", key := 1, columns := [{ name := "k", ty := .int }, { name := "n", ty := .int }] }

def bump : Handler Unit Int64 where
  txn _ := do
    let n ← match ← Txn.get counter [.int 0] with
      | some [_, .int n] => pure n
      | _ => pure 0
    discard <| Txn.upsert counter [.int 0, .int (n + 1)]
    pure n

abbrev Event := Call Unit ⊕ Reply Int64

def call (id : Nat) : Event := .inl { id, request := () }
def reply (id : Nat) (r : Result Int64) : Event := .inr { id, result := r }

def allows (events : List Event) : Bool :=
  (({ worlds := [{ db := Db.empty [counter] }] } : State Unit Int64).run {} bump (fun _ => [{}]) events).isSome

def modelTests : List (String × Bool) :=
  [ ("typed store model: calls one after another read what the earlier wrote",
      allows [call 0, reply 0 (.committed 0), call 1, reply 1 (.committed 1)]
        && !allows [call 0, reply 0 (.committed 0), call 1, reply 1 (.committed 0)]),
    ("typed store model: a lost COMMIT may have taken effect or not",
      allows [call 0, reply 0 .unknown, call 1, reply 1 (.committed 1)]
        && allows [call 0, reply 0 .unknown, call 1, reply 1 (.committed 0)]),
    ("typed store model: and may take effect later",
      allows [call 0, reply 0 .unknown, call 1, reply 1 (.committed 0), call 2, reply 2 (.committed 2)]),
    ("typed store model: a failed call never took effect",
      !allows [call 0, reply 0 (.failed .conflict), call 1, reply 1 (.committed 1)]),
    ("typed store model: calls at once take effect in either order, but each once",
      allows [call 0, call 1, reply 1 (.committed 0), reply 0 (.committed 1)]
        && !allows [call 0, call 1, reply 0 (.committed 0), reply 1 (.committed 0)]) ]

/-! ## Contexts and ids -/

def taken : Table := { name := "taken", key := 1, columns := [{ name := "id", ty := .int }] }

/-- Insert a row under the call's id: whether the id was free. -/
def claim : Handler Unit Bool where
  ids := 1
  txnAt c _ := Txn.insert taken [.int (c.id 0)]

def at_ (id : Int64) : Handler.Ctx 1 := { block := #v[id] }

def claims (ctxs : List (Handler.Ctx 1)) (events : List (Call Unit ⊕ Reply Bool)) : Bool :=
  (({ worlds := [{ db := Db.empty [taken] }] } : State Unit Bool).run {} claim (fun _ => ctxs) events).isSome

def contextTests : List (String × Bool) :=
  let call := fun (id : Nat) => (.inl { id, request := () } : Call Unit ⊕ Reply Bool)
  let reply := fun (id : Nat) (b : Bool) => (.inr { id, result := .committed b } : Call Unit ⊕ Reply Bool)
  [ ("typed store model: two calls may be given two ids, or the same one",
      claims [at_ 1, at_ 2] [call 0, reply 0 true, call 1, reply 1 true]
        && claims [at_ 1, at_ 2] [call 0, reply 0 true, call 1, reply 1 false]),
    ("typed store model: with one context, the second call finds its id taken",
      claims [at_ 1] [call 0, reply 0 true, call 1, reply 1 false]
        && !claims [at_ 1] [call 0, reply 0 true, call 1, reply 1 true]),
    ("typed store model: each call given its own ids, both find theirs free",
      (({ worlds := [{ db := Db.empty [taken] }] } : State Unit Bool).run {} claim (ownIds claim)
          [call 0, reply 0 true, call 1, reply 1 true]).isSome
        && !(({ worlds := [{ db := Db.empty [taken] }] } : State Unit Bool).run {} claim (ownIds claim)
          [call 0, reply 0 true, call 1, reply 1 false]).isSome),
    ("ids: a call takes of the lane held, which is dropped once it holds too few",
      let s := ({} : Ids.Supply).refill 1 1 4 2
      s == { lanes := [{ next := 3, limit := 5 }] }
        && s.take 1 2 == (some 3, { lanes := [{ next := 5, limit := 5 }] })
        && s.take 1 3 == (none, {}) && ({} : Ids.Supply).take 1 0 == (none, {})),
    ("ids: nothing is taken while fewer than `lanes_max` lanes are held",
      let s := ({} : Ids.Supply).refill 2 1 4 2
      s.take 2 1 == (none, s) && (s.take 1 1).1 == some 3),
    ("ids: a block fetched while `lanes_max` lanes are held is not kept",
      let s := (({} : Ids.Supply).refill 2 1 4 2).refill 2 5 4 2
      s.lanes.length == 2 && s.refill 2 9 4 2 == s),
    ("ids: calls in turn take of different blocks",
      ({} : Ids.Supply).given 2 4 [.fetched 1 1, .fetched 5 1, .held 1, .held 1, .held 1, .held 1]
        == [1, 5, 2, 6, 3, 7]),
    ("ids: a lane that holds too few is dropped, and the rest of a block fetched takes its place",
      ({} : Ids.Supply).given 2 4 [.fetched 1 2, .fetched 5 2, .held 2, .held 2, .held 2, .fetched 9 2,
          .held 2, .fetched 13 2, .held 2, .held 2]
        == [1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 13, 14, 11, 12, 15, 16]),
    ("ids: a context holds the ids from the first, in order",
      (Ids.context { now_ms := 7 } 40 3).block == #v[40, 41, 42]
        && (Ids.context { now_ms := 7 } 40 3).id 2 == 42 && (Ids.context { now_ms := 7 } 40 3).now_ms == 7),
    ("ids: the sequence's statements, and where a block starts",
      (Lanes.Postgres.Sql.Sequence.create {}).sql
          == "CREATE SEQUENCE \"lanes_ids\" AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE"
        && (Lanes.Postgres.Sql.Sequence.next {}).sql == "SELECT nextval('\"lanes_ids\"')::text"
        && Lanes.Postgres.Sql.quote "a\"b" == "\"a\"\"b\""
        && (Lanes.Postgres.Sql.Sequence.next { name := "a'b\"c" }).sql
          == "SELECT nextval('\"a''b\"\"c\"')::text"
        && Lanes.Postgres.Sql.Sequence.fetched { rows := [[some "2049"]] } == some 2049
        && Lanes.Postgres.Sql.Sequence.fetched { rows := [[some "0"]] } == none
        && Lanes.Postgres.Sql.Sequence.fetched { rows := [[none]] } == none
        && Lanes.Postgres.Sql.Sequence.fetched { rows := [] } == none),
    ("ids: a sequence that is missing, of another increment, that cycles or whose sessions cache "
      ++ "values is a difference",
      let diff := Lanes.Postgres.Sql.sequencesDiff [{}]
      diff [[some "lanes_ids", some "1024", some "false", some "1"]] == []
        && diff [[some "other", some "1", some "false", some "1"], [some "lanes_ids", some "1024", some "false", some "1"]] == []
        && diff [] == ["sequence missing: lanes_ids, increment 1024"]
        && (diff [[some "lanes_ids", some "1", some "false", some "1"]]).length == 1
        && (diff [[some "lanes_ids", some "1024", some "true", some "1"]]).length == 1
        && (diff [[some "lanes_ids", some "1024", some "false", some "20"]]).length == 1
        && Lanes.Postgres.Sql.sequencesDiff [] [[some "lanes_ids", some "1", some "false", some "1"]] == []) ]

def tests : List (String × Bool) :=
  meaningTests ++ sqlTests ++ retryTests ++ countTests ++ modelTests ++ contextTests

end LanesTests.Db
