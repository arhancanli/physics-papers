#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      one process at a time, one thread, below 280 MB, under a minute. Needs numpy and mpmath.
# The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for n in pulses certify cells; do l=$O/$n.log; "$PY" -B "$H/$n.py" > "$l" 2>&1 || bad "$l"; tail -1 "$l" | grep -q "^RESULT ALL PASSED$" || bad "$l, last line"; if grep -qE "BROKEN|Traceback|Warning|nan" "$l"; then bad "$l, a test broke"; fi; done
n=$(grep -c '^ok ' "$O/pulses.log"); [ "$n" = 13 ] || bad "number of tests $n"
c=$(grep -c '(must fail)' "$O/pulses.log"); [ "$c" = 2 ] || bad "number of controls $c"
[ "$(grep -c '^ok .*certified' "$O/certify.log")" = 2 ] && [ "$(grep -c '^ok .*refused.*(must fail)' "$O/certify.log")" = 2 ] || bad "interval proof"
[ "$(grep -c '^CELL' "$O/cells.log")" = 9 ] || bad "cells"
# the printed table is compared with the run; a changed parameter must be noticed
same() { grep '^CELL' "$1" | cmp -s - <(grep '^CELL' "$H/logs/cells.log"); }
same "$O/cells.log" || bad "the cells differ from the printed log"
"$PY" -B "$H/cells.py" 74.64 > "$O/damaged.log" 2>&1; grep -q '^CELL B' "$O/damaged.log" || bad "control did not run"; same "$O/damaged.log" && bad "control: a changed resistance was not noticed"; rm "$O/damaged.log"
echo "passed: 13 tests (2 of them controls that must fail), 2 interval proofs with 2 refusals, 9 rows of the table; a changed resistance is noticed"; echo "RESULT ALL PASSED"
