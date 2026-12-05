-- The to-dos, as `LanesTests.Fixtures.Todo.schema` declares them, in SQLite's SQL. The ids come from
-- the store's own table, `lanes_ids`, which it makes.
CREATE TABLE todos (
  id INTEGER NOT NULL,
  owner INTEGER NOT NULL,
  title TEXT COLLATE BINARY NOT NULL,
  done INT NOT NULL CHECK (done IN (0, 1)),
  PRIMARY KEY (id)
) STRICT, WITHOUT ROWID;
CREATE INDEX todos_by_title ON todos (owner, title);
