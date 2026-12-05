CREATE TABLE lines (
  seq bigint NOT NULL PRIMARY KEY,
  id bigint NOT NULL,
  body text COLLATE "C" NOT NULL
);
CREATE TABLE lines_staged (
  order_key bigint NOT NULL,
  id bigint NOT NULL,
  body text COLLATE "C" NOT NULL,
  PRIMARY KEY (order_key, id)
);
CREATE SEQUENCE lines_ids AS bigint INCREMENT BY 64 MINVALUE 1 NO CYCLE;
CREATE RULE lines_staged_notify AS ON INSERT TO lines_staged DO ALSO NOTIFY lines_staged;
