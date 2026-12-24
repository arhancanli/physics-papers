#!/bin/sh
# usage: sh programs/verify.sh [python] [logs]
#   without "logs": runs exact.py, both test programs and (if a C compiler "cc" is there) the walk into a new folder, about a minute, below 200 MB,
#                   and compares the results with each other and with the paper
#   with "logs":    only compares the reference logs in programs/logs with the paper
# A missing interpreter, a failed run, a control that does not fail, or a number that differs ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and scipy is needed"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"; NOTE=""
if [ "${2:-}" != logs ]; then
  LOGS=$(mktemp -d) || fail "no temporary folder"
  for p in exact program_one program_two; do echo "running $p"; "$PY" -I -B "$DIR/$p.py" > "$LOGS/$p.log" 2>&1 || { tail -5 "$LOGS/$p.log" >&2; fail "$p"; }; done
  if command -v cc >/dev/null 2>&1; then
    echo "running walk (3 000 000 particles, two cases)"
    cc -O2 -o "$LOGS/walk" "$DIR/walk.c" -lm || fail "walk.c does not compile"
    { "$LOGS/walk" 0.3 4 3000000 11 && "$LOGS/walk" 0.3 3 3000000 12; } > "$LOGS/walk.log" || fail "walk"
  else NOTE=" (without the walk: no C compiler)"; fi
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL VERIFIED$NOTE (logs: $LOGS)"
