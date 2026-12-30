#!/bin/bash
# usage: bash rebuild_all.sh PYTHON CXX OUTFOLDER      everything behind the theorems: certificates for all 36 corners (90 MB in OUTFOLDER/v), both programs, all ten cells, bands, ten points, tests, controls.
# About one hour, one thread, below 300 MB. Last line: RESULT ALL PASSED.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; CXX=${2:-c++}; O=${3:?outfolder}; mkdir -p "$O/v" || exit 1; O=$(cd "$O" && pwd); export BIN=$O VDIR=$O/v; cd "$H" || exit 1; . "$H/steps.sh"; echo "START $(date '+%Y-%m-%d %H:%M')"
compile; run "$O/ring" > "$O/ring.log"; [ "$(tail -1 "$O/ring.log")" = "RING CHECK PASSED" ] || bad "ring check"
LV=(J9 J11 J14 J20 J36 Jinf); for j in ${LV[*]}; do certificate $j; tables_b $j; echo "passed: certificate and tables, $j"; done
for p in a b; do for i in 0 1 2 3 4; do for x in 0 1; do cell ${LV[$i]} ${LV[$((i+1))]} $x $p || bad "minima, program $p"; done; done > "$O/cells_$p.log"
  run "$PY" "$H/conditions.py" "$H/trial_states.txt" "$VDIR" "$O/cells_$p.log" > "$O/conditions_$p.log" 2>&1; [ "$(tail -1 "$O/conditions_$p.log")" = "ALL CONDITIONS HOLD" ] || bad "conditions, program $p"; echo "passed: all ten cells, program $p"; done
for j in ${LV[*]}; do run "$PY" -B "$H/band_a.py" ${j}_ || bad "band, program A"; done > "$O/band_a.log"
for j in ${LV[*]}; do for x in 0 1 2; do for w in lo hi; do run "$O/band_b" "$VDIR" ${j}_x${x}_$w 0 .4 .7 .85 .9 || bad "band, program B"; done; done; done > "$O/band_b.log"
run "$PY" -B "$H/band_check.py" "$H/trial_states.txt" "$VDIR" "$O/band_a.log" "$O/band_b.log" > "$O/band_check.log" || bad "band"; echo "passed: band, both programs"
PT="9.9 .3836 3.1494 9.9 .4579 3.0133 12.32 .4774 3.9193 12.32 .5698 3.7499 16.471 .6382 5.2397 16.471 .7618 5.0132 25.714 .9964 8.1804 25.714 1.1893 7.8268 61.2 2.3715 19.4692 61.2 2.8305 18.6277"
run "$PY" -B "$H/pair_point.py" 12000 $PT > "$O/pair_points_a.log" || bad "ten points, program A"; [ "$(grep -c 'K0 IS THE ONLY MINIMUM' "$O/pair_points_a.log")" = 10 ] || bad "ten points, program A"; echo "passed: mass and lowest momentum at ten points, program A"
run "$PY" -B "$H/pair_point_b.py" 8000 $PT > "$O/pair_points_b.log" || bad "ten points, program B"; [ "$(grep -c 'K0 IS THE ONLY MINIMUM' "$O/pair_points_b.log")" = 10 ] || bad "ten points, program B"
run "$PY" "$H/compare_points.py" "$O/pair_points_a.log" "$O/pair_points_b.log" > "$O/compare_points.log" || bad "ten points: programs A and B do not agree"; echo "passed: the same with program B, intervals of A and B overlap"
run "$PY" -B "$H/test_operator.py" "$VDIR" J9_x0_lo J9_x2_hi > "$O/test_operator.log" 2>&1; tail -1 "$O/test_operator.log" | grep -q "^OPERATOR TEST PASSED" || bad "operator test"
run "$PY" -B "$H/two_bosons.py" > "$O/two_bosons.log" || bad "two bosons"; grep -q VIOLATED "$O/two_bosons.log" && bad "two bosons"; echo "passed: tests"
run "$PY" -B "$H/controls.py" > "$O/controls.log" 2>&1; [ "$(tail -1 "$O/controls.log")" = "CONTROLS PASSED" ] || bad "controls"; echo "refused as they must be: 3 controls"
echo "END $(date '+%Y-%m-%d %H:%M')"; echo "RESULT ALL PASSED"
