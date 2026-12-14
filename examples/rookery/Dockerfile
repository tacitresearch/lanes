# The image of rookery. Build it from this directory once `lake build` has written
# `lake-manifest.json`, which pins the commit of Lanes the image builds. Lanes must be required by
# `git`: in this repository rookery requires it by `path = "../.."`, which is outside this
# directory and so not in the build context; a copy of rookery outside the repository requires
# it by `git` instead.
#
#   docker build -t rookery .
#
# The app opens one store at start and refuses to start with none, or with two. On SQLite and
# PostgreSQL it also needs ROOKERY_KEY (signing) and ROOKERY_PEPPER (password hashes): each at
# least 32 bytes of text, the same on every instance, and different from each other
# (`openssl rand -base64 32` makes one). ROOKERY_KEY also signs live tokens on PostgreSQL unless
# LANES_LIVE_KEY is set:
#
#   docker run -p 8080:8080 -e DATABASE_URL=postgresql://USER@HOST/DB \
#     -e ROOKERY_KEY=KEY -e ROOKERY_PEPPER=PEPPER rookery
#   docker run -p 8080:8080 -v rookery:/var/lib/rookery -e DATABASE_URL=sqlite:/var/lib/rookery/rookery.db \
#     -e ROOKERY_KEY=KEY -e ROOKERY_PEPPER=PEPPER rookery
#   docker run -p 8080:8080 rookery --memory    # a trial: what it stores ends with the container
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
RUN lake build rookery

FROM debian:bookworm-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -r -s /usr/sbin/nologin app \
    && install -d -o app -g app /var/lib/rookery

WORKDIR /app
COPY --from=builder /app/.lake/build/bin/rookery /usr/local/bin/rookery

USER app
ENV LANES_HOST=0.0.0.0
ENV LANES_ORIGIN=http://localhost:8080
ENV LEAN_NUM_THREADS=2
EXPOSE 8080

HEALTHCHECK --interval=15s --timeout=3s --start-period=5s --retries=3 \
  CMD curl -fsS http://127.0.0.1:8080/healthz || exit 1

ENTRYPOINT ["/usr/local/bin/rookery", "8080"]
