#!/bin/sh
# sh verify.sh [python3]      about three minutes, less than 200 MB. Exit code 0 only if all tests pass AND the control fails.
set -e
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -r "$T"' EXIT
for f in set1/jump set1/full2d set2/temperature set3/jump_process set3/jump_gravity set3/trajectories; do
  cc -O2 -o "$T/$(basename $f)" "$HERE/$f.c" -lm
done
"$PY" -I -B "$HERE/check.py" "$T"
