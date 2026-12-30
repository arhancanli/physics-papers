#!/bin/sh
# usage: sh verify.sh PYTHON [OUTFOLDER]     runs all tests, and the controls that must violate the inequalities; one thread, about one minute, below 300 MB
# The programs test the theorems in floating point; the proofs are in the paper.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O"; O=$(cd "$O" && pwd); cd "$HERE" || exit 1; BAD=0; T0=$(date +%s)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
free() { k=0; while ! "$PY" -I -B guard.py > /dev/null 2>&1; do k=$((k+1)); [ $k -gt 360 ] && { echo "RESULT FAILED: the computer stayed busy for an hour"; exit 1; }; sleep 10; done; }
step() { # step NAME PATTERN PROGRAM ARGS : must end with code 0 and print a line that matches PATTERN
  n=$1; p=$2; shift 2; free; "$PY" -I -B "$@" > "$O/$n.log" 2>&1; c=$?
  if [ $c -eq 0 ] && grep -Eq "$p" "$O/$n.log"; then echo "ok    $n"; grep -vE "^RESULT|^ *$" "$O/$n.log" | sed 's/^/        /' | cut -c1-200; else echo "FAIL  $n (exit $c)"; tail -3 "$O/$n.log"; BAD=$((BAD+1)); fi; }
echo "== the inequalities (random systems, must hold)"
for s in 1 2 3; do step fock_$s "^RESULT OK" fock.py test $s; step fields_$s "^RESULT OK" fields.py test $s; step ground_$s "^RESULT OK" ground.py test $s; done
echo "== one condition dropped (must be violated)"
step none "^RESULT OK" fock.py control none
for k in field repulsion flux; do step $k "^RESULT VIOLATION" fock.py control $k; done
step flux_fields "^RESULT VIOLATION" fields.py control; step neighbours "^RESULT VIOLATION" ground.py neighbours
echo "== the figure"
step figure_data "^RESULT OK" ground.py figure "$O/figure.csv"; step figure "^RESULT OK" figure.py "$O/figure.csv" "$O/figure.pdf"
echo "time: $(($(date +%s)-T0)) s"; [ $BAD -eq 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED: $BAD problems"; exit 1; }
