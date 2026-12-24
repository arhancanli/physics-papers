#!/bin/sh
# usage: sh programs/verify.sh [python] [logs]
#   without "logs": compiles atoms.c, runs all programs one after the other (about two minutes, below 100 MB each) into a new folder and compares the results with the paper
#   with "logs":    only compares the reference logs in programs/logs with the paper (a second)
# A missing interpreter or compiler, a failed test, a control that does not fail, or a number that differs ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and scipy is needed"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS=$(mktemp -d) || fail "no temporary folder"
  for b in atoms atoms32; do
    if [ "$b" = atoms32 ]; then F=-DF32; else F=; fi
    ${CC:-cc} -O3 $F -o "$LOGS/$b" "$DIR/atoms.c" -lm || fail "a C compiler is needed for atoms.c"
  done
  for p in helium_one helium_two network electrostatics polarisation atoms_two atoms; do
    echo "running $p"; "$PY" -I -B "$DIR/$p.py" "$LOGS" > "$LOGS/$p.log" 2> "$LOGS/$p.err" || { tail -5 "$LOGS/$p.err" >&2; fail "$p"; }
  done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL TESTS PASSED (tests of single steps, not a verification of the proofs; logs: $LOGS)"
