#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER [full]     minutes, one thread, below 280 MB; needs numpy and scipy. The last line must be RESULT ALL PASSED.
# full: also n = 9, 10, 11 (two holes) and the floating-point runs for N = 278 and for three holes: about half an hour more. The text of the proofs (Sections 2 to 4) is not checked by programs.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { l=$1; c=$2; shift 2; p=$1; shift; "$PY" -B "$H/$p.py" "$@" > "$O/$l.log" 2>&1 || bad "$l"; tail -1 "$O/$l.log" | grep -q "^RESULT ok" || bad "$l"
  [ "$(grep -c '^CONTROL.*: refused$' "$O/$l.log")" = "$c" ] || bad "number of refused controls in $l"
  if grep -qE "ACCEPTED|FAIL|Traceback|nan" "$O/$l.log"; then bad "$l: a control was accepted or a test failed"; fi; echo "passed: $l, $c controls refused"; }
M=8; C=36; [ "${3:-}" = full ] && M=11 && C=60
run theorem_a_2 24 theorem_a 2 1 8; run theorem_a_3 54 theorem_a 3 1 18
"$PY" -B "$H/theorem_a.py" 3 18 18 overflow > "$O/overflow_a.log" 2>&1 && bad overflow_a; grep -q "int64 bound exceeded" "$O/overflow_a.log" || bad overflow_a; echo "passed: overflow_a, 1 control refused"
run lemma_1 30 lemma_1 30
"$PY" -B "$H/lemma_2.py" 40 > "$O/lemma_2.log" 2>&1 || bad lemma_2; [ "$(grep -o 'all true' "$O/lemma_2.log" | wc -l | tr -d ' ')" = 6 ] || bad lemma_2; echo "passed: lemma_2"
"$PY" -B "$H/lemma_2.py" 24 exch > "$O/lemma_2_exch.log" 2>&1; grep -q "h: FALSE at 23 of 23" "$O/lemma_2_exch.log" || bad "control exch of lemma_2"; echo "passed: lemma_2 without exchange, 1 control refused"
run two_holes $C two_holes "$H/two_holes.jsonl" 4 $M
for n in 5 6; do
  "$PY" -B "$H/three_holes.py" $n "$O/three_$n.json" > "$O/three_holes_$n.log" 2>&1 || bad "three holes $n"; grep -q "PROVED" "$O/three_holes_$n.log" || bad "three holes $n"; k=0
  for d in swap swap02 low high wrongS wrongL overflow $([ $n = 6 ] && echo hundL); do
    "$PY" -B "$H/three_holes.py" $n "$O/three_$n.json" $d > "$O/three_holes_${n}_$d.log" 2>&1; x="$O/three_holes_${n}_$d.log"
    if grep -qE "PROVED|Traceback" "$x"; then bad "control $d of three holes $n"; fi; grep -qiE "REFUSED|int64 bound exceeded" "$x" || bad "control $d of three holes $n"; k=$((k+1)); done
  echo "passed: three_holes_$n, $k controls refused"; done
"$PY" -B "$H/theorem_a_float.py" > "$O/theorem_a_float.log" 2>&1 || bad theorem_a_float; for n in 4 5 6; do "$PY" -B "$H/holes_float.py" $n two > "$O/holes_two_$n.log" 2>&1 || bad "holes_float $n"; done
if [ "${3:-}" = full ]; then "$PY" -B "$H/holes_float.py" 7 two > "$O/holes_two_7.log" 2>&1 || bad "holes_float 7"; for n in 5 6; do "$PY" -B "$H/holes_float.py" $n three > "$O/holes_three_$n.log" 2>&1 || bad "holes_float three $n"; done
  for n in 2 3 4 5 6 7 8 9 10 11 12 13 14; do "$PY" -B "$H/holes_float.py" $n order || bad "order $n"; done > "$O/order.log" 2>&1; [ "$(grep -c 'increasing in l: True' "$O/order.log")" = 13 ] || bad order; fi
"$PY" -B "$H/compare.py" "$O" > "$O/compare.log" 2>&1 || bad compare; tail -1 "$O/compare.log" | grep -q "^RESULT ok" || bad compare; echo "passed: compare"
echo "RESULT ALL PASSED"
