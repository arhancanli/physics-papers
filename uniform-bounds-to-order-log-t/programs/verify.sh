#!/bin/sh
# usage: sh verify.sh PYTHON [OUTFOLDER]     all tests, and the controls in which one hypothesis is dropped and the statement must fail; one thread, less than a minute on a free computer, below 300 MB
# The programs test the lemmas on finite cases and in floating point; the proofs are in the paper.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O"; O=$(cd "$O" && pwd); cd "$HERE" || exit 1; BAD=0; T0=$(date +%s)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
free() { k=0; while ! "$PY" -I -B guard.py > /dev/null 2>&1; do k=$((k+1)); [ $k -gt 360 ] && { echo "RESULT FAILED: the computer stayed busy for an hour"; exit 1; }; sleep 10; done; }
step() { # step NAME PATTERN PROGRAM ARGS : must end with code 0 and print a line that matches PATTERN
  n=$1; p=$2; shift 2; free; "$PY" -I -B "$@" > "$O/$n.log" 2>&1; c=$?
  if [ $c -eq 0 ] && grep -Eq "$p" "$O/$n.log"; then echo "ok    $n"; grep "^RESULT" "$O/$n.log" | sed 's/^/        /' | cut -c1-200; else echo "FAIL  $n (exit $c)"; tail -3 "$O/$n.log"; BAD=$((BAD+1)); fi; }
echo "== the lemmas (must hold)"
step graphs_a "^RESULT OK" graphs_a.py test; step graphs_b "^RESULT OK" graphs_b.py test; step geometry "^RESULT OK" geometry.py test
step sunset_methods "^RESULT OK" sunset.py compare; step sunset "^RESULT OK" sunset.py test "$O/sunset3.csv"; step majorant "^RESULT OK" majorant.py "$O/majorant.csv"
echo "== one hypothesis dropped (must fail)"
step control_insertions "^RESULT VIOLATION" graphs_a.py control; step control_rate "^RESULT VIOLATION" graphs_b.py control
step control_circle "^RESULT VIOLATION" geometry.py control; step control_one_dimension "^RESULT VIOLATION" sunset.py control "$O/sunset1.csv"
echo "== the figure"
step figure "^RESULT OK" figure.py "$O/sunset3.csv" "$O/sunset1.csv" "$O/figure.pdf"
echo "time: $(($(date +%s)-T0)) s"; [ $BAD -eq 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED: $BAD problems"; exit 1; }
