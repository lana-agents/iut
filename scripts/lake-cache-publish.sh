#!/usr/bin/env bash
# Publishes the output of scripts/lake-cache-pack.sh as the GitHub release `lake-cache-<key>`
# (run by CI after a successful build of main): `scripts/lake-cache-publish.sh [--dry-run] OUTDIR`.
#
# Needs `gh` with GH_TOKEN (contents: write) and GH_REPO. The assets of an existing release
# with the same key are replaced as follows: the parts are uploaded under names containing
# the commit (the old parts stay valid meanwhile), then the manifest is replaced last. The
# manifest swap is not atomic: `gh release upload --clobber` deletes the old asset before
# uploading the new one, so the manifest is briefly absent (downloads get a 404; the retries
# of scripts/fetch-lake-cache.sh cover this). Finally assets listed in neither the new nor
# the previous manifest are deleted: the previous generation of parts is kept for one more
# cycle, so a download that started with the old manifest can still finish. Of the releases `lake-cache-*` with other keys only the
# LAKE_CACHE_KEEP_OTHER (default 2) most recently created are kept. With --dry-run, only
# prints what it would do (needs read access only).
set -euo pipefail

dry=false
if [ "${1:-}" = --dry-run ]; then dry=true; shift; fi
out="${1:?usage: scripts/lake-cache-publish.sh [--dry-run] OUTDIR}"
keep_other="${LAKE_CACHE_KEEP_OTHER:-2}"

key="$(sed -n 's/^key //p' "$out/lake-cache-manifest.txt")"
commit="$(sed -n 's/^commit //p' "$out/lake-cache-manifest.txt")"
tag="lake-cache-$key"
mapfile -t parts < <(sed -n 's/^part \([^ ]*\) .*/\1/p' "$out/lake-cache-manifest.txt")
[ "${#parts[@]}" -gt 0 ] || { echo "lake-cache-publish: no parts in the manifest" >&2; exit 1; }

# Stage the parts under commit-specific names, with a manifest listing those names.
stage="$out/publish-stage"
rm -rf "$stage"
mkdir -p "$stage"
staged=()
for p in "${parts[@]}"; do
  new="${p/lake-cache.tar.xz/lake-cache-${commit:0:12}.tar.xz}"
  ln "$out/$p" "$stage/$new" 2>/dev/null || cp "$out/$p" "$stage/$new"
  staged+=("$stage/$new")
done
sed 's/^part lake-cache\.tar\.xz/part lake-cache-'"${commit:0:12}"'.tar.xz/' \
  "$out/lake-cache-manifest.txt" > "$stage/lake-cache-manifest.txt"

run() {
  echo "+ $*"
  if ! $dry; then "$@"; fi
}

notes="Prebuilt lake build outputs of iut and its non-Mathlib dependencies, for the
lake-manifest.json/lean-toolchain with key \`$key\`, built from $commit.
Use \`scripts/fetch-lake-cache.sh\`; this release is replaced by CI on later builds of main."

old_manifest=""
if gh release view "$tag" >/dev/null 2>&1; then
  old_manifest="$(gh release download "$tag" --pattern lake-cache-manifest.txt --output - 2>/dev/null)" \
    || old_manifest=""
  run gh release edit "$tag" --notes "$notes"
else
  run gh release create "$tag" --target "$commit" --prerelease --latest=false \
    --title "lake build cache $key" --notes "$notes"
fi
run gh release upload "$tag" --clobber "${staged[@]}"
run gh release upload "$tag" --clobber "$stage/lake-cache-manifest.txt"

# Keep the parts of the previous manifest for one more cycle. If it could not be read, delete
# nothing (a fresh release has nothing to clean; otherwise the next publish cleans up).
if [ -n "$old_manifest" ] && gh release view "$tag" >/dev/null 2>&1; then
  gh release view "$tag" --json assets --jq '.assets[].name' | while read -r asset; do
    if [ ! -e "$stage/$asset" ] && ! sed -n 's/^part \([^ ]*\) .*/\1/p' <<<"$old_manifest" | grep -qxF "$asset"; then
      run gh release delete-asset "$tag" "$asset" --yes
    fi
  done
fi

gh release list --limit 200 --json tagName,createdAt \
    --jq '[.[] | select(.tagName | startswith("lake-cache-"))] | sort_by(.createdAt) | reverse | .[].tagName' \
  | { grep -vxF "$tag" || true; } \
  | tail -n "+$((keep_other + 1))" \
  | while read -r old; do
      run gh release delete "$old" --yes --cleanup-tag
    done
