#!/bin/sh
# usage: PYTHON=python3 sh verify.sh     needs numpy and scipy; some minutes, below 300 MB
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; fail=0; O=$(mktemp) || exit 1
run() { echo "== $*"; "$PY" -B "$@" > "$O" 2>&1; s=$?; cat "$O"; }
run local_patterns_test.py 1 40; [ $s -eq 0 ] || fail=1
run local_patterns_test.py 2 40; [ $s -eq 0 ] || fail=1
echo "-- controls: V = 3t (stability must fail), V = 8t (main lemma must fail), V = 16t (theorem on bonds must fail)"
run local_patterns_test.py 3 40 1.5; awk '/rayleigh/ && $6 > 0 {ok=1} END {exit !ok}' "$O" || { echo "control did not fail"; fail=1; }
run local_patterns_test.py 3 40 4; awk '/lemmaD/ && $6 > 0 {ok=1} END {exit !ok}' "$O" || { echo "control did not fail"; fail=1; }
run local_patterns_test.py 3 40 8; awk '/bonds/ && $6 > 0 {ok=1} END {exit !ok}' "$O" || { echo "control did not fail"; fail=1; }
run frustrated_tori_test.py; grep -q '^PASS' "$O" || fail=1; grep -q 'FAILS (control' "$O" || fail=1
run heisenberg_bipartite_test.py 1; [ $s -eq 0 ] || fail=1
run space_time_test.py 5 300; [ $s -eq 0 ] || fail=1; awk '/^control/ {c=1} /T:cov-bound/ {if (!c && $2 > 1e-9) bad=1} /^ *NA/ {if (!c && $2 > 1e-9) bad=1; if (c && $2 > 1e-6) ctl=1} END {exit (bad || !ctl)}' "$O" || fail=1
run lines_and_thermal_test.py 11 30 0; [ $s -eq 0 ] || fail=1
echo "-- controls: V = 16t (bonds must fail), V = 3t (stability must fail)"
run lines_and_thermal_test.py 12 40 16; awk '/^  bonds K/ && $6 > 0 {ok=1} END {exit !ok}' "$O" || { echo "control did not fail"; fail=1; }
run lines_and_thermal_test.py 13 40 3; awk '/^  stability/ && $6 > 0 {ok=1} END {exit !ok}' "$O" || { echo "control did not fail"; fail=1; }
rm -f "$O"
if [ $fail -eq 0 ]; then echo "ALL TESTS PASS (floating point; the theorems are proved in the paper)"; else echo "FAILED"; fi
exit $fail
