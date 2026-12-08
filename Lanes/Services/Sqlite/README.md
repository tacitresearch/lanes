# SQLite

SQLite as a store of the typed store's transactions, in a file or in memory. Status: **checked:
model plus oracle**: every operation's answer on the SQLite linked is compared with
`SqlOp.apply` (`LanesTests/Sqlite/Sql.lean`), and the store's runs with the model
(`LanesTests/Oracle/Service/Sqlite.lean`).

- **Client.** `IO/Binding.lean` binds `native/sqlite.c`, over SQLite 3.52.0 vendored in
  `native/sqlite/` (`TRUSTED.md`, "SQLite"). `IO/Session.lean` keeps a connection's statements
  prepared and runs an attempt on it.
- **SQL.** `Sql.lean` compiles the query subset to SQLite's SQL and says what each answer means;
  `Attempt.lean` says what an attempt sends after each answer. Both are pure and proved
  (`docs/CLAIMS.md`, "SQLite").
- **Store.** `IO/Database.lean` is `Sqlite.Database`, on a file or `:memory:`: the store an
  application's `main` gives for a `sqlite:PATH` URL (`Db.Choice.of`), as `LanesTests/Sqlite/Store.lean`
  tests. Its calls run on a core's loop, each attempt off the core's thread on one of the
  server's offload threads (`Cores.Place.offloadCancellable`), and every other call on the
  database's runner (`Lanes/Runtime/IO/Runner.lean`). What `lanes new` writes links it
  (`Sqlite.App.backend`). `Store.lean` decides what it
  sends: its tables of migrations and of ids, and the comparison of the file's tables with a
  declared schema.
- **Model.** The typed `DbM` store's (`Lanes/Db/DbMModel.lean`), as for PostgreSQL.
- **Oracle.** The SQLite linked itself: runs of the store recorded in `oracles/sqlite/` and
  checked against the model (`oracles/README.md`).

SQLite is a Lake library of its own, `LanesSqlite`, in Lanes's package: only a program that
imports a module of `Lanes.Services.Sqlite` compiles and links its C. `import Lanes.Services`
leaves it out.
