#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      one process at a time, one thread, below 280 MB, about five minutes. Needs numpy.
# The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { l=$O/$1.log; shift; "$PY" -B "$@" > "$l" 2>&1 || bad "$l"; tail -1 "$l" | grep -q "^RESULT ALL PASSED$" || bad "$l, last line"; if grep -qE "BROKEN|Traceback|Warning|nan" "$l"; then bad "$l, a test broke"; fi; }
run matrix "$H/matrix.py"; run fullline "$H/fullline.py" "$O/matrix.log"; run pairs "$H/pairs.py"
n=$(grep -c '^ok ' "$O/matrix.log"); [ "$n" = 10 ] || bad "number of tests $n"
c=$(grep -c '(must fail)' "$O/matrix.log"); [ "$c" = 4 ] || bad "number of controls $c"
v=$(grep -c '^ok .*masses x' "$O/fullline.log"); [ "$v" = 36 ] && [ "$(grep -c '^TC ' "$O/matrix.log")" = 36 ] || bad "number of values $v"
grep -q '^ok .*refused (must fail)' "$O/fullline.log" || bad "control of program 2"
# a T_c that is one per cent wrong must be noticed
echo "TC A 1 1 0.2131" > "$O/damaged.txt"; "$PY" -B "$H/fullline.py" "$O/damaged.txt" > "$O/damaged.log" 2>&1; grep -q "^BROKEN A" "$O/damaged.log" && grep -q "RESULT FAILED" "$O/damaged.log" || bad "control: a wrong temperature was not noticed"; rm "$O/damaged.txt" "$O/damaged.log"
for f in matrix pairs; do diff <(grep -E '^(ROW|EDGE|PAIR|HEAVY)' "$O/$f.log") <(grep -E '^(ROW|EDGE|PAIR|HEAVY)' "$H/logs/$f.log") > /dev/null || bad "$f: the tables differ from the printed log"; done
echo "passed: 10 tests, 36 temperatures by the second program, tables as printed; 6 controls fail as they must"; echo "RESULT ALL PASSED"
