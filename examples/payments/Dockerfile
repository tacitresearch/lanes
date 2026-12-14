# The image of the shop. Build it from this directory once `lake build` has written
# `lake-manifest.json`, which pins the commit of Lanes the image builds. Lanes must be required by
# `git`: a `path` outside this directory, as this example's `../..`, is not in the build context.
#
#   docker build -t shop .
#
# It opens one store at start and refuses to start with none, or with two, and refuses to start
# without the Stripe account's key and its webhook's secret (`.env.example`):
#
#   docker run -p 8080:8080 -e DATABASE_URL=postgresql://USER@HOST/DB \
#     -e STRIPE_SECRET_KEY=sk_test_... -e STRIPE_WEBHOOK_SECRET=whsec_... shop
#
# Its charge worker runs in every replica; one started with `--worker-only` runs it with no
# public route. A one-shot command names the binary, since `cli` must come first:
#
#   docker run --entrypoint /usr/local/bin/shop -e DATABASE_URL=... shop cli status 1
#
# More: https://github.com/tacitresearch/lanes/blob/main/docs/DEPLOY.md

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
RUN lake build shop

FROM debian:bookworm-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -r -s /usr/sbin/nologin app \
    && install -d -o app -g app /var/lib/shop

WORKDIR /app
COPY --from=builder /app/.lake/build/bin/shop /usr/local/bin/shop

USER app
ENV LANES_HOST=0.0.0.0
ENV LANES_ORIGIN=http://localhost:8080
ENV LEAN_NUM_THREADS=2
EXPOSE 8080

HEALTHCHECK --interval=15s --timeout=3s --start-period=5s --retries=3 \
  CMD curl -fsS http://127.0.0.1:8080/healthz || exit 1

ENTRYPOINT ["/usr/local/bin/shop", "8080"]
