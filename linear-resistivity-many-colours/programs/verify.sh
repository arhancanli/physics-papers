#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of the paper and all tests: about two minutes, one thread, below 280 MB.
# Needs numpy. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are on paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; shift; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run steps; run model; run tower; run metal_b; run metal_a; run compare "$O/metal_a.log" "$O/metal_b.log"
# controls inside the programs: wrong laws must be refused, and none of them may be missing
ctl() { [ "$(grep -c '^CONTROL.*: refused' "$O/$1.log")" = "$2" ] || bad "controls of $1"; }
ctl steps 5; ctl model 4; ctl tower 6; ctl compare 2
# a damaged output must be refused by the comparison
sed 's/^DATA T=0.003 Jc=0.6 rho\/T=2.5/DATA T=0.003 Jc=0.6 rho\/T=2.6/' "$O/metal_a.log" > "$O/damaged.txt"; cmp -s "$O/damaged.txt" "$O/metal_a.log" && bad "damage"
"$PY" -B "$H/compare.py" "$O/damaged.txt" "$O/metal_b.log" | tail -1 | grep -q "^RESULT ok" && bad "damaged output accepted"; rm -f "$O/damaged.txt"
grep -lE "ACCEPTED|^FAIL|Traceback|Warning" "$O"/steps.log "$O"/model.log "$O"/tower.log "$O"/metal_a.log "$O"/metal_b.log "$O"/compare.log && bad "a control was accepted or a test failed"
echo "passed: controls"; echo "RESULT ALL PASSED"
