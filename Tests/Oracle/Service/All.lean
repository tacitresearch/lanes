/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Service.S3
import Tests.Oracle.Service.S3Post
import Tests.Oracle.Service.S3Multipart
import Tests.Oracle.Service.Postgres
import Tests.Oracle.Service.Db
import Tests.Oracle.Service.Edges
import Tests.Oracle.Service.Histories
import Tests.Oracle.Service.Faults
import Tests.Oracle.Service.Migrations
import Tests.Oracle.Service.Stripe
import Tests.Oracle.Service.Sqlite
import Tests.Aws.SesMoto
import Tests.Aws.SqsMoto
import Tests.Redis.Oracle

/-! The service oracles of Lanes, and the check of their records for `lake test`. -/

namespace Tests.Oracle.Service

def oracles : List Oracle :=
  [S3.oracle, S3Post.oracle, S3Multipart.oracle, Postgres.oracle, Typed.oracle, Edges.oracle,
    Histories.oracle, Faults.oracle, Migrations.oracle, Checks.SesMoto.oracle, Checks.SqsMoto.oracle,
    Stripe.oracle, SqliteStore.oracle, Tests.Redis.Oracle.oracle, Tests.Redis.Oracle.pubsubOracle]

def replayAll : IO (List (String × Bool)) :=
  return (← oracles.mapM (·.replayFile)).flatten

end Tests.Oracle.Service
