#!/usr/bin/env bash
# Prints the key of the downloadable lake build cache: the first 12 hex digits of
# sha256(lake-manifest.json ++ lean-toolchain). The cache of a main build is published as the
# GitHub release `lake-cache-<key>` (see scripts/lake-cache-pack.sh, scripts/fetch-lake-cache.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
cat lake-manifest.json lean-toolchain | sha256sum | cut -c1-12
