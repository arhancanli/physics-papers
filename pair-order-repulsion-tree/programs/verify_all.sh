#!/bin/sh
# usage: sh verify_all.sh [python] [output directory]     runs every program; the last line must be ALL PASSED.  Two to five minutes, below 300 MB.
PY=${1:-python3}; export OUT=${2:-out}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; bad=0
need() { grep -q "$2" "$OUT/$1.log" || { echo "FAILED: $1"; bad=1; }; }
: > "$OUT/plaquette_ball.log"; : > "$OUT/dimer_ball.log"
for u in "1 2" "1 1" "3 2" "2 1" "5 2" "3 1" "7 2" "4 1" "9 2"; do
  $PY "$D/plaquette_ball.py" $u >> "$OUT/plaquette_ball.log" 2>&1
  $PY "$D/dimer_ball.py" $u one >> "$OUT/dimer_ball.log" 2>&1; $PY "$D/dimer_ball.py" $u all >> "$OUT/dimer_ball.log" 2>&1
done
for u in "1 2" "1 1"; do $PY "$D/plaquette_ball.py" $u layer >> "$OUT/plaquette_ball.log" 2>&1; done
[ "$(grep -c '^RESULT ok' "$OUT/plaquette_ball.log")" = 11 ] || { echo "FAILED: plaquette_ball"; bad=1; }
[ "$(grep -c "^RESULT a' < 0" "$OUT/dimer_ball.log")" = 9 ] && [ "$(grep -c "^RESULT a' > 0" "$OUT/dimer_ball.log")" = 9 ] || { echo "FAILED: dimer_ball"; bad=1; }
$PY "$D/plaquette_integer.py" > "$OUT/plaquette_integer.log" 2>&1; need plaquette_integer "^RESULT part 1 exact"
$PY "$D/magnet_float.py" .98914 .98891 1 300 > "$OUT/magnet_float.log" 2>&1; $PY "$D/magnet_float.py" .98591 .98433 1 300 >> "$OUT/magnet_float.log" 2>&1; need magnet_float "^RESULT m2 >= 0.02"
$PY "$D/magnet_integer.py" "$D/mult_U1_2.json" 200 0.018 > "$OUT/magnet_integer.log" 2>&1; $PY "$D/magnet_integer.py" "$D/mult_U1.json" 200 0.018 >> "$OUT/magnet_integer.log" 2>&1
[ "$(grep -c 'OK > 0.018' "$OUT/magnet_integer.log")" = 2 ] || { echo "FAILED: magnet_integer"; bad=1; }
$PY "$D/parameters.py" > "$OUT/parameters.log" 2>&1; need parameters "^RESULT"
$PY "$D/test_grains.py" > "$OUT/test_grains.log" 2>&1; need test_grains "^RESULT"
$PY "$D/test_electrons.py" > "$OUT/test_electrons.log" 2>&1; need test_electrons "^RESULT electrons ok"
# controls with wrong data: must be refused
$PY "$D/plaquette_ball.py" 5 1 > "$OUT/control.log" 2>&1; $PY "$D/plaquette_integer.py" control >> "$OUT/control.log" 2>&1; $PY "$D/magnet_integer.py" "$D/mult_U1.json" 200 0.021 >> "$OUT/control.log" 2>&1
[ "$(grep -c REFUSED "$OUT/control.log")" = 3 ] || { echo "FAILED: a control was not refused"; bad=1; }
[ $bad = 0 ] && echo "ALL PASSED" || { echo "NOT ALL PASSED"; exit 1; }
