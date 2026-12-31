#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      one process at a time, one thread, below 280 MB, a few minutes. Needs numpy and scipy.
# The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { l=$O/$1.log; shift; "$PY" -B "$@" >> "$l" 2>&1 || bad "$l"; tail -1 "$l" | grep -q "^RESULT ALL PASSED$" || bad "$l, last line"; if grep -qE "BROKEN|Traceback|nan" "$l"; then bad "$l, a test broke"; fi; }
for n in t2limit budget crosscheck; do : > "$O/$n.log" || exit 1; done
run t2limit "$H/t2limit.py"
for k in "0 1" "2 3" "4 5" 6; do run budget "$H/budget.py" 72 4 $k; done
run crosscheck "$H/crosscheck.py" "$O"
n=$(grep -c '^ok ' "$O/t2limit.log"); [ "$n" = 20 ] || bad "number of tests $n"
c=$(grep -c '^ok .*(must fail)' "$O/t2limit.log"); [ "$c" = 5 ] || bad "number of controls $c"
[ "$(grep -c '^POINT' "$O/budget.log")" = 7 ] || bad "number of optimized trains"
[ "$(grep -c '^ok ' "$O/crosscheck.log")" = 7 ] || bad "number of cross-checks"
# control: a log with one changed digit must be refused by the cross-check
D=$O/damaged; mkdir -p "$D"; sed 's/T1 0\.0832 share 0\.645/T1 0.0832 share 0.646/' "$O/t2limit.log" > "$D/t2limit.log"; cp "$O/budget.log" "$D/"; cmp -s "$O/t2limit.log" "$D/t2limit.log" && bad "control: nothing was damaged"
"$PY" -B "$H/crosscheck.py" "$D" A | tail -1 | grep -q "^RESULT BROKEN$" || bad "control: the damaged log was accepted"; rm -r "$D"
echo "passed: $n tests, $c of them controls that must fail; 7 optimized trains below the budget line; 7 cross-checks by other routes; a damaged log is refused"; echo "RESULT ALL PASSED"
