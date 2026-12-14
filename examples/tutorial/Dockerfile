# The image of potluck. Build it from this directory once `lake build` has written
# `lake-manifest.json`, which pins the commit of Lanes the image builds. Lanes must be required by
# `git`, as `lanes new` writes it unless given `--lanes-path`: a `path` outside this directory is
# not in the build context.
#
#   docker build -t potluck .
#
# The app opens one store at start and refuses to start with none, or with two. On PostgreSQL its
# live table also needs LANES_LIVE_KEY: KEY is at least 32 bytes of text, the same on every
# instance (`openssl rand -hex 32` makes one):
#
#   docker run -p 8080:8080 -e DATABASE_URL=postgresql://USER@HOST/DB -e LANES_LIVE_KEY=KEY potluck
#   docker run -p 8080:8080 -v potluck:/var/lib/potluck \
#     -e DATABASE_URL=sqlite:/var/lib/potluck/potluck.db potluck
#   docker run -p 8080:8080 potluck --memory    # a trial: what it stores ends with the container
#
# Set LANES_ORIGIN to the origin browsers see (https://example.com) wherever that is not
# http://localhost:8080, or the app refuses their POSTs. More:
# https://github.com/tacitresearch/lanes/blob/main/docs/DEPLOY.md

FROM debian:bookworm-slim AS builder

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git build-essential \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/usr/local/elan
ENV PATH="/usr/local/elan/bin:${PATH}"

WORKDIR /app
COPY lean-toolchain ./
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "$(cat lean-toolchain)"

# Lanes, in a layer of its own: a change to the app's sources does not build it again. These are
# the libraries that `import Lanes` and the PostgreSQL and SQLite stores link.
COPY lakefile.toml lake-manifest.json ./
RUN lake build lanes/Lanes:static lanes/LanesLib:static lanes/LanesRuntime:static \
    lanes/LanesDb:static lanes/LanesWeb:static lanes/LanesServices:static lanes/LanesSqlite:static

COPY . .
RUN lake build potluck

FROM debian:bookworm-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -r -s /usr/sbin/nologin app \
    && install -d -o app -g app /var/lib/potluck

WORKDIR /app
COPY --from=builder /app/.lake/build/bin/potluck /usr/local/bin/potluck

USER app
ENV LANES_HOST=0.0.0.0
ENV LANES_ORIGIN=http://localhost:8080
ENV LEAN_NUM_THREADS=2
EXPOSE 8080

HEALTHCHECK --interval=15s --timeout=3s --start-period=5s --retries=3 \
  CMD curl -fsS http://127.0.0.1:8080/healthz || exit 1

ENTRYPOINT ["/usr/local/bin/potluck", "8080"]
