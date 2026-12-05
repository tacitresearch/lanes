/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.S3
import LanesTests.Oracle.Service.S3Post
import LanesTests.Oracle.Service.S3Multipart
import LanesTests.Oracle.Service.Db
import LanesTests.Oracle.Service.Edges
import LanesTests.Oracle.Service.Histories
import LanesTests.Oracle.Service.Faults
import LanesTests.Oracle.Service.Migrations
import LanesTests.Oracle.Service.Sqlite
import LanesTests.Redis.Oracle

/-! The service oracles of Lanes, and the check of their records for `lake test`. -/

namespace LanesTests.Oracle.Service

def oracles : List Oracle :=
  [S3.oracle, S3Post.oracle, S3Multipart.oracle, Typed.oracle, Edges.oracle,
    Histories.oracle, Faults.oracle, Migrations.oracle,
    SqliteStore.oracle, LanesTests.Redis.Oracle.oracle, LanesTests.Redis.Oracle.pubsubOracle]

def replayAll : IO (List (String × Bool)) :=
  return (← oracles.mapM (·.replayFile)).flatten

end LanesTests.Oracle.Service
