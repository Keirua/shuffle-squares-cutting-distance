#!/usr/bin/env bash
# The main theorems. Needs only Lean 4, no Mathlib. Takes a few seconds.
set -euo pipefail
cd "$(dirname "$0")/unbounded"; export LEAN_PATH="$PWD"; LEAN="${LEAN:-lean}"
for f in Unbounded Queue Potential Ineq Shrink Count3 Three Sanity; do "$LEAN" -o "$f.olean" "$f.lean"; done
