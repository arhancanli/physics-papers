#!/bin/bash
# usage: ./verify_all.sh [part ...]   parts: sums p1 p2 p3 v1 v2 w1 w2 beta altered dim small ; no argument = all.  One process at a time, below 500 MB.
# needs python3 (PY) with numpy, scipy (small only), mpmath and python-flint. OUT = folder for the output.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; O=${OUT:-./out}; mkdir -p "$O"; C=../certificate/cert_beta_3.json; X=../certificate/control_beta_2.9.json
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
bad=0; say() { echo "$1 : $2"; [ "$2" = PASSED ] || bad=1; }
accept() { n=$1; l=$2; shift 2; $PY "$@" > "$O/$l.log" 2>&1 && tail -1 "$O/$l.log" | grep -q ACCEPTED && say "$n" PASSED || say "$n" FAILED; grep -E "criterion|K E|K b|c <=|kappa" "$O/$l.log"; }
refuse() { n=$1; l=$2; why=$3; shift 3; $PY "$@" > "$O/t" 2>&1; r=$?; cat "$O/t" >> "$O/$l.log"; [ $r = 1 ] && tail -1 "$O/t" | grep -q "REFUSED.*$why" && say "$n refused" PASSED || say "$n refused" FAILED; tail -1 "$O/t" | cut -c1-190; rm -f "$O/t"; }
for part in ${@:-sums p1 p2 p3 v1 v2 w1 w2 beta altered dim small}; do case $part in
sums) (cd .. && shasum -a 256 -c SHA256SUMS > /dev/null 2>&1) && say "checksums" PASSED || say "checksums" FAILED;;
p1) accept "Theorem 1, Wilson, beta = 3, program 1" wilson1 prog1.py $C;;
p2) accept "Theorem 1, Wilson, beta = 3, program 2" wilson2 prog2.py $C;;
p3) for f in walks3 count3 vertex3; do ${CC:-cc} -O2 -o "$O/$f" $f.c -lm || bad=1; done; "$O/count3" 2>/dev/null > "$O/count.txt"; accept "Theorems 1 and 2, all couplings, program 3" program3 prog3.py "$O" $C 24;;
v1) accept "Theorem 1, Villain, b = 1.39, program 1" villain1 prog1.py villain 139/100;;
v2) accept "Theorem 1, Villain, b = 1.39, program 2" villain2 prog2.py villain 139/100;;
w1) accept "Theorem 2, b = 1.41, beta = 5.56, program 1" loops1 prog1.py perimeter 139/25 141/100; accept "Theorem 2, b = 1.5, beta = 6, program 1" loops1b prog1.py perimeter 6 3/2;;
w2) accept "Theorem 2, b = 1.41, beta = 5.56, program 2" loops2 prog2.py perimeter 139/25 141/100; accept "Theorem 2, b = 1.5, beta = 6, program 2" loops2b prog2.py perimeter 6 3/2;;
beta) : > "$O/beta.log"; for q in 1 2; do refuse "best certificate found at beta = 2.9, program $q" beta "no solution" prog$q.py $X; refuse "Villain b = 1.3, program $q" beta "no solution" prog$q.py villain 13/10; refuse "Theorem 2 at beta = 5.5, b = 1.41, program $q" beta "(Q)" prog$q.py perimeter 11/2 141/100; done;;
altered) : > "$O/altered.log"; for q in 1 2; do for a in "beta:(Q)" "l1:(P)" "e33:(V)" "weight:weights"; do $PY alter.py $C "$O/a.json" ${a%%:*}; refuse "altered certificate (${a%%:*}), program $q" altered "${a#*:}" prog$q.py "$O/a.json"; done; refuse "altered walk counts, program $q" altered "length 4" prog$q.py $C --altered-count; done; rm -f "$O/a.json";;
dim) accept "dimension 4" dim4 dimension.py 4; : > "$O/dim3.log"; refuse "dimension 3" dim3 "points" dimension.py 3;;
small) $PY small_tests.py $C > "$O/small_tests.log" 2>&1 && say "small tests" PASSED || say "small tests" FAILED; tail -1 "$O/small_tests.log";;
*) echo "unknown part $part"; bad=1;; esac; done
[ $bad = 0 ] && echo "ALL REQUESTED PARTS PASSED" || { echo "SOMETHING FAILED"; exit 1; }
