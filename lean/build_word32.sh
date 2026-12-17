#!/usr/bin/env bash
# The explicit 32-letter word: an exhaustive check in the Lean kernel. Takes several minutes.
set -euo pipefail
cd "$(dirname "$0")/word32"; export LEAN_PATH="$PWD"; export LEAN="${LEAN:-lean}"
"$LEAN" -o Defs.olean Defs.lean
seq 0 32 | xargs -P"${JOBS:-2}" -I{} bash -c '"$LEAN" -j1 -o S{}.olean S{}.lean'
"$LEAN" -o Main.olean Main.lean
