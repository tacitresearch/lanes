# SQLite

SQLite as a store of the typed store's transactions, in a file or in memory. Status: **checked:
model plus oracle** for the SQL of the query subset: every operation's answer on the SQLite
linked is compared with `Op.apply` (`Tests/Sqlite/Sql.lean`).

- **Client.** `IO/Binding.lean` binds `native/sqlite.c`, over SQLite 3.52.0 vendored in
  `native/sqlite/` (`TRUSTED.md`, "SQLite"). `IO/Session.lean` keeps a connection's statements
  prepared and runs an attempt on it.
- **SQL.** `Sql.lean` compiles the query subset to SQLite's SQL and says what each answer means;
  `Attempt.lean` says what an attempt sends after each answer. Both are pure and proved
  (`docs/CLAIMS.md`, "SQLite").
- **Model.** The typed store's (`Lanes/Db/Model.lean`), as for PostgreSQL.
- **Oracle.** The SQLite linked itself (`oracles/README.md`).

SQLite is a Lake library of its own, `LanesSqlite`, in Lanes's package: only a program that
imports a module of `Lanes.Services.Sqlite` compiles and links its C. `import Lanes.Services`
leaves it out.
