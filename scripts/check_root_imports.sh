#!/usr/bin/env bash
# Verify all .lean files are imported: `scripts/check_root_imports.sh Iut Iut4Sec1`.
#
# The root files `Iut.lean` and `Iut4Sec1.lean` carry the standard copyright header,
# which `mk_all --check` (a byte-for-byte comparison with the generated import list)
# does not know about. So check that each root file is exactly the standard header,
# one blank line, and then precisely what `mk_all` generates: strip the header,
# run `mk_all --check` on the remainder, and restore the file in every case.
set -euo pipefail
cd "$(dirname "$0")/.."

# The comparator roots live in `Comparator/` (`srcDir = "Comparator"` in `lakefile.toml`); a
# tracked root-level `Challenge.lean` or `Solution.lean` is always an accident.
stray="$(git ls-files -- Challenge.lean Solution.lean)"
if [ -n "$stray" ]; then
  echo "stray root-level files are tracked (the real ones are in Comparator/):" >&2
  echo "$stray" >&2
  exit 1
fi

check_root_imports() {
  local lib="$1"
  local root="$lib.lean"
  local backup
  backup="$(mktemp "${TMPDIR:-/tmp}/iut-root-imports.XXXXXX")"
  cp "$root" "$backup"
  if ! head -n 6 "$root" | python3 -c '
import re, sys
header = re.compile(
    r"/-\nCopyright \(c\) \d{4} [^\n]+\. All rights reserved\.\n"
    r"Released under Apache 2\.0 license as described in the file LICENSE\.\n"
    r"Authors: [^\n]+\n-/\n\n\Z")
sys.exit(0 if header.match(sys.stdin.read()) else 1)'; then
    echo "$root must start with the standard copyright header followed by one blank line"
    rm -f "$backup"
    return 1
  fi
  local status=0
  tail -n +7 "$backup" > "$root"
  lake exe mk_all --lib "$lib" --git --check || status=$?
  cp "$backup" "$root"
  rm -f "$backup"
  return "$status"
}

libs=("$@")
[ "${#libs[@]}" -gt 0 ] || libs=(Iut Iut4Sec1)
failed=0
for lib in "${libs[@]}"; do
  check_root_imports "$lib" || failed=1
done
exit "$failed"
