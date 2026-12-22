#!/usr/bin/env bash
# Packs the lake build outputs that `lake exe cache get` does not provide, for the downloadable
# build cache (see scripts/fetch-lake-cache.sh): `scripts/lake-cache-pack.sh OUTDIR`.
#
# Run after a complete `lake build`. Archives `.lake/build` of iut and of every package in
# `lake-manifest.json` except mathlib and mathlib's own dependencies (those listed in
# `.lake/packages/mathlib/lake-manifest.json`), including the `.trace`/`.hash` files lake uses
# to decide that a module is up to date. Paths in the archive are relative to the repository
# root. Writes to OUTDIR:
#   lake-cache.tar.xz.part-NN   the xz-compressed tar, split into parts below GitHub's 2 GiB
#                               limit for release assets (concatenate them to decompress);
#   lake-cache-manifest.txt     the key, the commit, the packages and the parts with sha256.
# Manifest packages without `.lake/build` (not imported by any target) are skipped with a warning
# and listed as `notbuilt NAME REV` in lake-cache-manifest.txt.
set -euo pipefail

out="${1:?usage: scripts/lake-cache-pack.sh OUTDIR}"
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
rm -f "$out"/lake-cache.tar.xz.part-* "$out"/lake-cache-manifest.txt

key="$(scripts/lake-cache-key.sh)"
strip() { sed 's/[«»]//g'; }

# Packages provided by `lake exe cache get`.
provided="$( { echo mathlib; jq -r '.packages[].name' .lake/packages/mathlib/lake-manifest.json; } | strip)"

paths=(.lake/build)
packages=()
notbuilt=()
while IFS=$'\t' read -r name rev; do
  if grep -qxF "$name" <<<"$provided"; then
    continue
  fi
  if [ ! -d ".lake/packages/$name/.lake/build" ]; then
    # Not imported by any target of the repository, so `lake build` never compiles it.
    echo "lake-cache-pack: warning: .lake/packages/$name/.lake/build is missing; skipping $name (not built)" >&2
    notbuilt+=("$name $rev")
    continue
  fi
  paths+=(".lake/packages/$name/.lake/build")
  packages+=("$name $rev")
done < <(jq -r '.packages[] | [.name, .rev] | @tsv' lake-manifest.json | strip)

# xz rather than zstd: xz is available almost everywhere (the agent sandboxes have no zstd).
tar --sort=name -cf - "${paths[@]}" \
  | xz -T0 "-${LAKE_CACHE_XZ_LEVEL:-3}" \
  | split -b 1900M -d -a 2 - "$out/lake-cache.tar.xz.part-"

{
  echo "key $key"
  echo "commit $(git rev-parse HEAD)"
  echo "toolchain $(cat lean-toolchain)"
  echo "created $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  for p in "${packages[@]}"; do echo "package $p"; done
  for p in "${notbuilt[@]}"; do echo "notbuilt $p"; done
  for f in "$out"/lake-cache.tar.xz.part-*; do
    echo "part $(basename "$f") $(sha256sum "$f" | cut -d' ' -f1) $(stat -c %s "$f")"
  done
} > "$out/lake-cache-manifest.txt"
