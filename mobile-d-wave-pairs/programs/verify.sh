#!/bin/bash
# usage: bash verify.sh PYTHON CXX OUTFOLDER      one cell of parameters (J from 9 to 11, t'/J from .0425 to .05: the one with the smallest margins), both programs, and the controls.
# About a quarter of an hour, one thread, below 250 MB. numpy and scipy needed. Last line: RESULT ALL PASSED. All ten cells: rebuild_all.sh.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; CXX=${2:-c++}; O=${3:?outfolder}; mkdir -p "$O/v" || exit 1; O=$(cd "$O" && pwd); export BIN=$O VDIR=$O/v; cd "$H" || exit 1; . "$H/steps.sh"
echo "START $(date '+%Y-%m-%d %H:%M')"
compile; run "$O/ring" > "$O/ring.log"; [ "$(tail -1 "$O/ring.log")" = "RING CHECK PASSED" ] || bad "ring check"
for j in J9 J11; do certificate $j; tables_b $j; done; echo "passed: certificates for 12 corners, label tables equal in programs A and B"
for p in a b; do cell J9 J11 1 $p > "$O/cells_$p.log" || bad "minima, program $p"
  run "$PY" "$H/conditions.py" "$H/trial_states.txt" "$VDIR" "$O/cells_$p.log" 1 > "$O/conditions_$p.log" 2>&1; [ "$(tail -1 "$O/conditions_$p.log")" = "ALL CONDITIONS HOLD" ] || bad "conditions, program $p"; done
grep -h "^cell" "$O/conditions_a.log"; echo "passed: minima and conditions of this cell with the numbers of each program alone"
run "$PY" -B "$H/test_operator.py" "$VDIR" J9_x2_hi > "$O/test_operator.log" 2>&1; tail -1 "$O/test_operator.log" | grep -q "^OPERATOR TEST PASSED" || bad "operator test"; echo "passed: test with exact fermion signs"
run "$PY" -B "$H/controls.py" > "$O/controls.log" 2>&1; [ "$(tail -1 "$O/controls.log")" = "CONTROLS PASSED" ] || bad "controls"; echo "refused as they must be: 3 controls"
echo "END $(date '+%Y-%m-%d %H:%M')"; echo "RESULT ALL PASSED"
