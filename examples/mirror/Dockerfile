# The image of mirror. Build it from this directory once `lake build` has written
# `lake-manifest.json`, which pins the commit of Lanes the image builds. Lanes must be required by
# `git`: this example requires it by `path` (`../..`), which is not in the build context, so copy
# the example out and require Lanes by `git` before building its image.
#
#   docker build -t mirror .
#
# The mirror has no database. It needs the bucket it reads and the credentials it reads it with
# (README.md, "Environment"), given with -e or in an --env-file:
#
#   docker run -p 8080:8080 --env-file .env mirror
#
# Each replica keeps its own cache and breaker, which a restart empties and closes. More:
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
# the libraries that `import Lanes` and the S3 client link.
COPY lakefile.toml lake-manifest.json ./
RUN lake build lanes/Lanes:static lanes/LanesLib:static lanes/LanesRuntime:static \
    lanes/LanesDb:static lanes/LanesWeb:static lanes/LanesServices:static

COPY . .
RUN lake build mirror

FROM debian:bookworm-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -r -s /usr/sbin/nologin app

WORKDIR /app
COPY --from=builder /app/.lake/build/bin/mirror /usr/local/bin/mirror

USER app
ENV LANES_HOST=0.0.0.0
ENV LANES_ORIGIN=http://localhost:8080
ENV LEAN_NUM_THREADS=2
EXPOSE 8080

HEALTHCHECK --interval=15s --timeout=3s --start-period=5s --retries=3 \
  CMD curl -fsS http://127.0.0.1:8080/healthz || exit 1

ENTRYPOINT ["/usr/local/bin/mirror", "8080"]
