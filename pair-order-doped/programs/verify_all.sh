#!/bin/sh
# Runs all programs behind the computer-assisted steps and all controls, writes the output to out/ and compares it with logs/.
# usage: sh verify_all.sh [python]          exit status 0 only if every program succeeds and every control is refused
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1; mkdir -p out; st=0
same() { if cmp -s "out/$1" "logs/$1"; then echo "    same output as logs/$1"; else echo "    output differs from logs/$1; compare the two files"; fi; }
run() { n=$1; shift; "$PY" "$@" > "out/$n.log" 2>&1 || st=1; r=$(grep '^RESULT' "out/$n.log") && echo "$r  ($n)" || { echo "NO RESULT: $n"; st=1; }; same "$n.log"; }
ctl() { n=control_$1; shift; if "$PY" "$@" > "out/$n.log" 2>&1; then echo "CONTROL NOT REFUSED: $n"; st=1; elif grep -q '^REFUSED' "out/$n.log"; then echo "control refused  ($n)"; else echo "CONTROL FAILED FOR ANOTHER REASON: $n"; st=1; fi; }
for u in "1 2" "1 1" "3 2" "2 1" "5 2" "3 1" "7 2" "4 1" "9 2"; do
  s=$(echo $u | tr ' ' '_'); run plaquette_ball_$s plaquette_ball.py $u; run plaquette_integer_$s plaquette_integer.py $u
done
for c in "5 1" "2 1 wrong-edge" "2 1 double-alpha"; do s=$(echo $c | tr ' ' '_'); ctl ball_$s plaquette_ball.py $c; ctl integer_$s plaquette_integer.py $c; done
run infrared_float infrared_float.py; run infrared_integer infrared_integer.py; ctl infrared_float infrared_float.py control; ctl infrared_integer infrared_integer.py control
run bosons_float bosons_float.py check boxes.txt; run bosons_integer bosons_integer.py boxes.txt; ctl bosons_float bosons_float.py check boxes.txt control; ctl bosons_integer bosons_integer.py boxes.txt control
run graphs_float graphs_float.py out; run graphs_integer graphs_integer.py out; ctl graphs_float graphs_float.py out control; ctl graphs_integer graphs_integer.py out control
[ $st -eq 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $st
