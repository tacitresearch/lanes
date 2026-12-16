#!/usr/bin/env bash
# Install the standalone `lanes` CLI binary from GitHub Releases.
#
# Usage:
#   curl -fsSL https://raw.githubusercontent.com/tacitresearch/lanes/main/scripts/install.sh | bash
#
# Environment variables:
#   LANES_VERSION      Release tag to install (e.g. v0.1.0). Defaults to the latest release.
#   LANES_INSTALL_DIR  Destination directory for the `lanes` binary. Defaults to "$HOME/.local/bin".
#   LANES_REPO         GitHub repository (owner/repo). Defaults to "tacitresearch/lanes".

set -euo pipefail

LANES_REPO="${LANES_REPO:-tacitresearch/lanes}"
LANES_INSTALL_DIR="${LANES_INSTALL_DIR:-$HOME/.local/bin}"
LANES_VERSION="${LANES_VERSION:-}"

die() {
  echo "lanes install: error: $*" >&2
  exit 1
}

need_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "required command not found: $1"
}

detect_target_prefix() {
  local os arch
  os="$(uname -s)"
  arch="$(uname -m)"

  case "$os" in
    Linux)
      case "$arch" in
        x86_64|amd64) echo "lanes-x86_64-unknown-linux-gnu" ;;
        aarch64|arm64) echo "lanes-aarch64-unknown-linux-gnu" ;;
        *) die "unsupported Linux architecture: $arch (build from source with 'lake build lanes')" ;;
      esac
      ;;
    Darwin)
      case "$arch" in
        arm64|aarch64) echo "lanes-arm64-apple-darwin" ;;
        x86_64) echo "lanes-x86_64-apple-darwin" ;;
        *) die "unsupported macOS architecture: $arch (build from source with 'lake build lanes')" ;;
      esac
      ;;
    *)
      die "unsupported OS: $os (see https://github.com/${LANES_REPO}#quick-start for other platforms)"
      ;;
  esac
}

sha256_file() {
  local file="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$file" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$file" | awk '{print $1}'
  else
    echo ""
  fi
}

fetch_api() {
  local url="$1"
  local -a headers=(-H "Accept: application/vnd.github+json" -H "X-GitHub-Api-Version: 2022-11-28")
  if [ -n "${GITHUB_TOKEN:-}" ]; then
    headers+=(-H "Authorization: Bearer ${GITHUB_TOKEN}")
  fi
  curl -fsSL "${headers[@]}" "$url"
}

resolve_asset() {
  local json_file="$1"
  local prefix="$2"

  if command -v python3 >/dev/null 2>&1; then
    python3 - "$json_file" "$prefix" <<'PY'
import json, sys

with open(sys.argv[1], "r", encoding="utf-8") as f:
    data = json.load(f)

prefix = sys.argv[2]
tag = data.get("tag_name") or ""
assets = data.get("assets") or []

archive = None
for a in assets:
    name = a.get("name") or ""
    if name.startswith(prefix) and name.endswith(".tar.gz"):
        archive = a
        break

if not archive:
    sys.exit(1)

checksum_url = ""
expected_sha256 = ""
archive_name = archive["name"]
for a in assets:
    if a.get("name") == archive_name + ".sha256":
        checksum_url = a.get("browser_download_url") or ""
        break

digest = archive.get("digest") or ""
if digest.startswith("sha256:"):
    expected_sha256 = digest[len("sha256:"):]

print(tag)
print(archive_name)
print(archive.get("browser_download_url") or "")
print(expected_sha256)
print(checksum_url)
PY
  elif command -v jq >/dev/null 2>&1; then
    local tag name url digest sha_url
    tag="$(jq -r '.tag_name // ""' "$json_file")"
    name="$(jq -r --arg p "$prefix" '[.assets[] | select((.name | startswith($p)) and (.name | endswith(".tar.gz")))][0].name // ""' "$json_file")"
    [ -n "$name" ] || return 1
    url="$(jq -r --arg n "$name" '.assets[] | select(.name == $n) | .browser_download_url // ""' "$json_file")"
    digest="$(jq -r --arg n "$name" '.assets[] | select(.name == $n) | .digest // ""' "$json_file")"
    sha_url="$(jq -r --arg n "${name}.sha256" '.assets[] | select(.name == $n) | .browser_download_url // ""' "$json_file")"
    printf '%s\n%s\n%s\n%s\n%s\n' "$tag" "$name" "$url" "${digest#sha256:}" "$sha_url"
  else
    local tag url name
    tag="$(grep -m1 '"tag_name"' "$json_file" | sed -E 's/.*"tag_name"[[:space:]]*:[[:space:]]*"([^"]+)".*/\1/')"
    url="$(grep -oE "https://github\.com/${LANES_REPO}/releases/download/[^\"]*/${prefix}[^\"]*\.tar\.gz" "$json_file" | head -n 1 || true)"
    [ -n "$url" ] || return 1
    name="${url##*/}"
    printf '%s\n%s\n%s\n\n\n' "$tag" "$name" "$url"
  fi
}

tmpdir=""
cleanup() {
  if [ -n "$tmpdir" ]; then
    rm -rf "$tmpdir"
  fi
}

main() {
  need_cmd curl
  need_cmd tar
  need_cmd uname

  local target_prefix api_url version_tag
  target_prefix="$(detect_target_prefix)"

  if [ -n "$LANES_VERSION" ]; then
    version_tag="$LANES_VERSION"
    case "$version_tag" in
      v*) ;;
      *) version_tag="v${version_tag}" ;;
    esac
    api_url="https://api.github.com/repos/${LANES_REPO}/releases/tags/${version_tag}"
  else
    api_url="https://api.github.com/repos/${LANES_REPO}/releases/latest"
  fi

  tmpdir="$(mktemp -d)"
  trap cleanup EXIT

  echo "Fetching release metadata from ${LANES_REPO}..."
  local json_file="${tmpdir}/release.json"
  fetch_api "$api_url" > "$json_file" \
    || die "failed to fetch release metadata from ${api_url}"

  local resolved_file="${tmpdir}/asset.txt"
  resolve_asset "$json_file" "$target_prefix" > "$resolved_file" \
    || die "no release archive matching '${target_prefix}*.tar.gz' found in release"

  local tag="" asset_name="" asset_url="" expected_sha256="" checksum_url=""
  {
    IFS= read -r tag || true
    IFS= read -r asset_name || true
    IFS= read -r asset_url || true
    IFS= read -r expected_sha256 || true
    IFS= read -r checksum_url || true
  } < "$resolved_file"

  [ -n "$asset_url" ] || die "missing download URL for ${asset_name}"

  echo "Downloading Lanes ${tag} (${asset_name})..."
  local archive="${tmpdir}/${asset_name}"
  curl -fL --progress-bar "$asset_url" -o "$archive" \
    || die "failed to download ${asset_url}"

  if [ -n "$checksum_url" ]; then
    local checksum_file="${tmpdir}/${asset_name}.sha256"
    curl -fsSL "$checksum_url" -o "$checksum_file" \
      || die "failed to download checksum file ${checksum_url}"
    expected_sha256="$(awk '{print $1}' "$checksum_file" | head -n 1)"
  fi

  if [ -n "$expected_sha256" ]; then
    local actual_sha256
    actual_sha256="$(sha256_file "$archive")"
    if [ -n "$actual_sha256" ]; then
      if [ "$actual_sha256" != "$expected_sha256" ]; then
        die "SHA-256 mismatch for ${asset_name} (expected ${expected_sha256}, got ${actual_sha256})"
      fi
      echo "Verified SHA-256 checksum."
    else
      echo "lanes install: warning: neither sha256sum nor shasum found; skipping checksum verification" >&2
    fi
  fi

  local bin_entry
  bin_entry="$(tar -tzf "$archive" | grep -E '^(\./)?(\.lake/build/)?bin/lanes$' | head -n 1 || true)"
  [ -n "$bin_entry" ] || die "archive ${asset_name} does not contain bin/lanes"

  tar -xzf "$archive" -C "$tmpdir" "$bin_entry" \
    || die "failed to extract ${bin_entry} from ${asset_name}"

  local extracted_bin="${tmpdir}/${bin_entry#./}"
  [ -f "$extracted_bin" ] || die "extracted binary not found at ${extracted_bin}"

  mkdir -p "$LANES_INSTALL_DIR"
  chmod 755 "$extracted_bin"
  mv -f "$extracted_bin" "${LANES_INSTALL_DIR}/lanes"

  echo "Installed lanes ${tag} to ${LANES_INSTALL_DIR}/lanes"
  case ":${PATH}:" in
    *":${LANES_INSTALL_DIR}:"*) ;;
    *)
      echo ""
      echo "Add ${LANES_INSTALL_DIR} to your PATH to run 'lanes' directly:"
      echo "  export PATH=\"${LANES_INSTALL_DIR}:\$PATH\""
      ;;
  esac
  echo ""
  echo "Next: create your first app with:"
  echo "  lanes new my-app --rev ${tag}"
}

main "$@"
