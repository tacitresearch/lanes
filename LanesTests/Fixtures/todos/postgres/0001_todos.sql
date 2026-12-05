-- The to-dos, as `LanesTests.Fixtures.Todo.schema` declares them. Uniqueness by title is not a
-- constraint: it is the invariant every transaction keeps (`LanesTests.Fixtures.Todo.preserves`).
CREATE TABLE todos (
  id bigint NOT NULL PRIMARY KEY,
  owner bigint NOT NULL,
  title text COLLATE "C" NOT NULL,
  done boolean NOT NULL
);
CREATE INDEX todos_by_title ON todos (owner, title);
-- The to-dos' ids. Each instance takes 1024 at a time, so an add reads and writes no shared row.
CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;
