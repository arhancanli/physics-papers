#!/bin/sh
# Runs every check of the paper (about two minutes, below 280 MB). Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter; LOGS=... a folder for the logs (otherwise a new temporary one; programs/logs holds ours).
cd "$(dirname "$0")/programs" || exit 1
L="${LOGS:-$(mktemp -d)}"; mkdir -p "$L"; P="${PYTHON:-python3}"
"$P" -B rim_rule.py > "$L"/rim_rule.log; a=$?; cat "$L"/rim_rule.log
"$P" -B second_stream.py > "$L"/second_stream.log; b=$?; cat "$L"/second_stream.log
"$P" -B crossing_test.py > "$L"/crossing_test.log; f=$?; cat "$L"/crossing_test.log
"$P" -B practice.py > "$L"/practice.log; g=$?; cat "$L"/practice.log
"$P" -B rim_area.py example.txt > "$L"/rim_area.log; c=$?; cat "$L"/rim_area.log
# the truth is 0.5; two probes per gap may be wrong by 1 per cent. Control that must miss: the same file with two probe lines exchanged
awk 'NR==4{k=$0;next} NR==5{print;print k;next} {print}' example.txt > "$L"/spoilt.txt; "$P" -B rim_area.py "$L"/spoilt.txt > "$L"/spoilt.log; cat "$L"/spoilt.log
near() { awk '{x=$(NF-1)/0.5-1; exit !(x<0.01 && x>-0.01)}' "$1"; }; near "$L"/rim_area.log; d=$?; near "$L"/spoilt.log && e=1 || e=0
[ $a -eq 0 ] && [ $b -eq 0 ] && [ $c -eq 0 ] && [ $d -eq 0 ] && [ $e -eq 0 ] && [ $f -eq 0 ] && [ $g -eq 0 ] && echo "ALL CHECKS PASSED" || { echo "A CHECK FAILED"; exit 1; }
