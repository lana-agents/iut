#!/usr/bin/env bash
# Downloads the prebuilt lake build cache of iut, so that `lake build` only compiles what
# changed on the current branch instead of all non-Mathlib dependencies.
#
# Usage (from anywhere in the checkout):
#   scripts/fetch-lake-cache.sh [--force] [--strict | --deps-strict] [--no-check]
#
# 1. runs `lake exe cache get` (Mathlib and its dependencies);
# 2. downloads the release `lake-cache-<key>` of lana-agents/iut, key = first 12 hex digits of
#    sha256(lake-manifest.json ++ lean-toolchain) (scripts/lake-cache-key.sh). CI publishes it
#    after every successful build of main. If there is no release for this key (the branch
#    changed lake-manifest.json or lean-toolchain), the newest `lake-cache-*` release is used
#    with a warning; dependencies whose revision differs are then rebuilt by lake.
#    Public URLs, plain curl, no token needed. Needs curl, xz, tar.
# 3. extracts `.lake/build` of iut and of the non-Mathlib packages into place;
# 4. runs `lake build --no-build` and reports the modules that are not up to date (lake lists
#    the first stale module of each chain; their dependents are stale too). Modules of iut
#    changed on this branch are expected here; run `lake build` to rebuild them.
#
# Idempotent: a cache that was already extracted is not downloaded again (--force does).
# Exit status: non-zero if the download or extraction failed; with --strict also if any module
# is stale, with --deps-strict if a module of a dependency (not of iut itself) is stale.
#
# Environment: LAKE_CACHE_REPO (default lana-agents/iut); LAKE_CACHE_LOCAL=DIR takes the
# assets from DIR (output of scripts/lake-cache-pack.sh) instead of downloading them (CI test);
# LAKE_CACHE_404_TRIES (default 4) is the number of attempts per asset when GitHub answers with
# an HTTP error such as 404, as happens briefly while a release is being republished.
set -euo pipefail

force=false
check=default
for arg in "$@"; do
  case "$arg" in
    --force) force=true ;;
    --strict) check=strict ;;
    --deps-strict) check=deps-strict ;;
    --no-check) check=none ;;
    -h|--help) sed -n '2,/^set -euo/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    *) echo "fetch-lake-cache: unknown argument $arg" >&2; exit 2 ;;
  esac
done

repo="${LAKE_CACHE_REPO:-lana-agents/iut}"
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

log() { echo "fetch-lake-cache: $*" >&2; }
die() { log "error: $*"; exit 1; }

for tool in curl xz tar lake; do
  command -v "$tool" >/dev/null || die "$tool is not installed"
done

# lake and `cache get` write to ~/.cache; use a directory in the checkout if $HOME is read-only.
if [ -z "${XDG_CACHE_HOME:-}" ] && ! { mkdir -p "$HOME/.cache" && [ -w "$HOME/.cache" ]; } 2>/dev/null; then
  export XDG_CACHE_HOME="$root/.cache-home"
fi

# Runs a command, showing its output only if it fails.
quiet() {
  local logf status=0
  logf="$(mktemp)"
  "$@" >"$logf" 2>&1 || status=$?
  if [ "$status" -ne 0 ]; then cat "$logf" >&2; fi
  rm -f "$logf"
  return "$status"
}

log "fetching the Mathlib cache (lake exe cache get)"
quiet lake exe cache get || die "lake exe cache get failed"

# fetch_asset TAG ASSET: writes the asset to stdout.
fetch_asset() {
  if [ -n "${LAKE_CACHE_LOCAL:-}" ]; then
    cat "$LAKE_CACHE_LOCAL/$2"
  else
    # A release that is being republished may answer 404 for a moment: retry a few times.
    local i=1 status=0
    while :; do
      status=0
      curl -fsSL --retry 3 "https://github.com/$repo/releases/download/$1/$2" || status=$?
      # exit status 22 is an HTTP error (404 included); data already written is not repeated
      # because the 404 body is not output with -f.
      if [ "$status" -ne 22 ] || [ "$i" -ge "${LAKE_CACHE_404_TRIES:-4}" ]; then return "$status"; fi
      log "download of $2 failed (HTTP error), retrying in $((i * 5))s"
      sleep $((i * 5))
      i=$((i + 1))
    done
  fi
}

key="$(scripts/lake-cache-key.sh)"
tag="lake-cache-$key"
manifest="$(fetch_asset "$tag" lake-cache-manifest.txt 2>/dev/null)" || manifest=""
if [ -n "${LAKE_CACHE_LOCAL:-}" ]; then
  [ -n "$manifest" ] || die "no lake-cache-manifest.txt in $LAKE_CACHE_LOCAL"
  tag="lake-cache-$(sed -n 's/^key //p' <<<"$manifest")"
fi
if [ -z "$manifest" ]; then
  # The releases API lists the newest release first.
  newest="$(curl -fsSL "https://api.github.com/repos/$repo/releases?per_page=100" \
    | grep -o '"tag_name": *"lake-cache-[0-9a-f]*"' | head -n 1 | grep -o 'lake-cache-[0-9a-f]*')" \
    || die "no release lake-cache-* found in $repo"
  manifest="$(fetch_asset "$newest" lake-cache-manifest.txt)" \
    || die "could not download lake-cache-manifest.txt of $newest"
  tag="$newest"
fi
if [ "$tag" != "lake-cache-$key" ]; then
  log "warning: no cache for this lake-manifest.json/lean-toolchain (key $key); using $tag" \
    "instead, dependencies with other revisions will need rebuilding"
fi
commit="$(sed -n 's/^commit //p' <<<"$manifest")"
# Packages that main never built are not in the archive; targets of iut do not need them.
nb="$(sed -n 's/^notbuilt \([^ ]*\) .*/\1/p' <<<"$manifest" | paste -sd' ')"
if [ -n "$nb" ]; then log "note: the cache has no build of $nb (not built by main)"; fi

stamp="$root/.lake/lake-cache-stamp"
stamp_value="$tag $(sha256sum <<<"$manifest" | cut -c1-64)"
if ! $force && [ -f "$stamp" ] && [ "$(cat "$stamp")" = "$stamp_value" ]; then
  log "$tag (main ${commit:0:12}) is already extracted"
else
  mapfile -t parts < <(sed -n 's/^part \([^ ]*\) .*/\1/p' <<<"$manifest")
  [ "${#parts[@]}" -gt 0 ] || die "the manifest of $tag lists no parts"
  size="$(awk '$1 == "part" { s += $4 } END { printf "%.1f", s / 2^30 }' <<<"$manifest")"
  log "downloading and extracting $tag (main ${commit:0:12}, $size GiB)"
  rm -f "$stamp"
  mkdir -p "$root/.lake"
  # xz verifies the integrity of the stream; a truncated or corrupt download fails here.
  # A broken connection mid-stream (or a release being republished) restarts the extraction,
  # after re-fetching the manifest: the part names change when the release is republished.
  extract_ok=false
  for attempt in 1 2 3; do
    if for part in "${parts[@]}"; do
         fetch_asset "$tag" "$part" || exit 1
       done | xz -dc -T0 | tar -xf - -C "$root"; then
      extract_ok=true
      break
    fi
    log "download or extraction failed (attempt $attempt of 3)"
    sleep $((attempt * 5))
    if new="$(fetch_asset "$tag" lake-cache-manifest.txt 2>/dev/null)" && [ -n "$new" ] \
        && [ "$new" != "$manifest" ]; then
      log "the manifest of $tag changed (republished); using the new parts"
      manifest="$new"
      mapfile -t parts < <(sed -n 's/^part \([^ ]*\) .*/\1/p' <<<"$manifest")
      [ "${#parts[@]}" -gt 0 ] || die "the manifest of $tag lists no parts"
      stamp_value="$tag $(sha256sum <<<"$manifest" | cut -c1-64)"
    fi
  done
  $extract_ok || die "download or extraction of $tag failed (rerun to retry)"
  echo "$stamp_value" > "$stamp"
fi

[ "$check" != none ] || exit 0

log "checking with lake build --no-build"
if out="$(lake build --no-build 2>&1)"; then
  log "all targets are up to date"
  exit 0
fi
mapfile -t stale < <(sed -n '/^Some required targets logged failures:/,$ s/^- \([^: ]*\).*/\1/p' <<<"$out")
if [ "${#stale[@]}" -eq 0 ]; then
  echo "$out" >&2
  die "lake build --no-build failed"
fi
own=()
deps=()
for m in "${stale[@]}"; do
  f="${m//.//}.lean"
  if [ -f "$f" ] || [ -f "Comparator/$f" ]; then own+=("$m"); else deps+=("$m"); fi
done
if [ "${#own[@]}" -gt 0 ]; then
  log "stale modules of iut (changed relative to the cache; they and their dependents need rebuilding):"
  printf '  %s\n' "${own[@]}" >&2
fi
if [ "${#deps[@]}" -gt 0 ]; then
  log "stale modules of dependencies (not covered by the cache):"
  printf '  %s\n' "${deps[@]}" >&2
fi
log "run lake build to rebuild them"
case "$check" in
  strict) exit 1 ;;
  deps-strict) [ "${#deps[@]}" -eq 0 ] || exit 1 ;;
esac
exit 0
