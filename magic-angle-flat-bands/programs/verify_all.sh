#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3 and all parts. One thread, less than 700 MB; a part takes from a few seconds to a few minutes.
#   groups: quick (figures of the paper against the logs, comparison at Gamma, controls)   rows (all rows of Theorem 1.1, programs A, B, C)   range (Theorem 1.3, programs A, B)
#   single parts: paper  A-gamma B-gamma  A-controls B-controls C-controls  A-row-NAME B-row-NAME C-row-NAME  A-range-SET-I B-range-SET-I
#   NAME: 105-70 105-80 108-70 108-80 110-70 110-80 105-82      SET-I: E1-0 ... E1-5, E2-0 ... E2-2, E3-0 ... E3-2
# Variables: OUT = folder of the logs; WAIT = a command that is run before each part (for example a script that waits until the computer is idle)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift; [ $# -gt 0 ] || set -- quick rows range
OUT="${OUT:-${TMPDIR:-/tmp}/flat-pair-$$}"; mkdir -p "$OUT" || exit 1; BAD=0; NUM=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
N="105-70 105-80 108-70 108-80 110-70 110-80 105-82"; LIST=""
for p in "$@"; do case $p in
  quick) LIST="$LIST paper A-gamma B-gamma A-controls B-controls C-controls";;
  rows)  for r in $N; do LIST="$LIST A-row-$r B-row-$r C-row-$r"; done;;
  range) for x in A B; do for i in 0 1 2 3 4 5; do LIST="$LIST $x-range-E1-$i"; done; for s in E2 E3; do for i in 0 1 2; do LIST="$LIST $x-range-$s-$i"; done; done; done;;
  *) LIST="$LIST $p";; esac; done
bin() { [ -x "$OUT/cert_b" ] || { L="-llapack -lblas"; [ "$(uname)" = Darwin ] && L="-framework Accelerate"; ${CXX:-c++} -std=c++17 -O3 -ffp-contract=off cert_b.cpp $L -o "$OUT/cert_b" || exit 1; }; }
for p in $LIST; do
  [ -z "$WAIT" ] || $WAIT; f="$OUT/$p.log"; x=${p#?-}
  case $p in
    paper) "$PY" -I -B check_paper.py ../logs > "$f" 2>&1;;
    A-gamma|A-controls) "$PY" -I -B cert_a.py "$x" > "$f" 2>&1;;
    A-row-*) "$PY" -I -B cert_a.py row "${p#A-row-}" > "$f" 2>&1;;
    A-range-*|B-range-*) s=${p#?-range-}; i=${s#*-}; s=${s%-*}; [ "$s" = E1 ] && n=6 || n=3
      case $p in A*) "$PY" -I -B cert_a.py range $s $i $n > "$f" 2>&1;; *) bin; "$OUT/cert_b" range $s $i $n > "$f" 2>&1;; esac;;
    B-gamma|B-controls) bin; "$OUT/cert_b" "$x" > "$f" 2>&1;;
    B-row-*) bin; "$OUT/cert_b" row "${p#B-row-}" > "$f" 2>&1;;
    C-controls) "$PY" -I -B cert_c.py controls > "$f" 2>&1;;
    C-row-*) "$PY" -I -B cert_c.py row "${p#C-row-}" > "$f" 2>&1;;
    *) echo "RESULT unknown part $p FAILED" > "$f";; esac
  t=$(tail -1 "$f"); echo "$t"; NUM=$((NUM + 1)); case $t in "RESULT "*OK) ;; *) BAD=$((BAD + 1)); echo "  failed: $p, see $f";; esac
done
echo "logs: $OUT"; if [ "$BAD" = 0 ]; then echo "RESULT verify_all: $NUM parts, PASS"; else echo "RESULT verify_all: $BAD of $NUM parts, FAIL"; exit 1; fi
