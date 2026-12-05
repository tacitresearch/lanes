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

COPY . .
RUN lake build counter

FROM debian:bookworm-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -r -s /usr/sbin/nologin app

WORKDIR /app
COPY --from=builder /app/.lake/build/bin/counter /usr/local/bin/counter
COPY --from=builder /app/migrations ./migrations

USER app
ENV LANES_HOST=0.0.0.0
ENV LANES_ORIGIN=http://localhost:8080
ENV LEAN_NUM_THREADS=2
EXPOSE 8080

HEALTHCHECK --interval=15s --timeout=3s --start-period=5s --retries=3 \
  CMD curl -fsS http://127.0.0.1:8080/healthz || exit 1

ENTRYPOINT ["/usr/local/bin/counter", "8080"]
