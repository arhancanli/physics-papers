#!/bin/sh
# Runs both sets of programs, all controls and tests.  usage: sh verify.sh [python] [C++ compiler]
# Exit status 0 and the last line ALL VERIFIED only if every step gives the stated result. Without Python (3.10+, numpy, scipy) or without
# a C++17 compiler the script fails. Output goes to the new folder out/ ; logs/ holds the output of an earlier run. About three minutes, 300 MB.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; CXX="${2:-c++}"; st=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
[ "$("$PY" -c 'import sys, numpy, scipy.sparse.linalg; print("ready" if sys.version_info >= (3, 10) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.10 or newer with numpy and scipy does not start: $PY"; echo "FAILED"; exit 1; }
rm -rf out; mkdir out || exit 1
for p in onehole pair; do "$CXX" -O2 -std=c++17 -o "out/$p" "first/$p.cpp" 2> "out/$p.compile" || { echo "the compiler $CXX does not translate first/$p.cpp"; echo "FAILED"; exit 1; }; done
GRID="$(cat grid.txt)"; [ "$(cat grid.txt | wc -w | tr -d ' ')" = 15 ] || { echo "grid.txt damaged"; echo "FAILED"; exit 1; }
# step NAME EXPECTED-LAST-LINE COMMAND...   the command must end with status 0 and with this last line
step() { n="$1"; want="$2"; shift 2; "$@" > "out/$n.log" 2>&1; s=$?
  if [ $s -eq 0 ] && [ "$(tail -1 "out/$n.log")" = "$want" ] && ! grep -q 'Traceback\|Warning\|STOP' "out/$n.log"; then echo "passed   $n"; else echo "FAILED   $n (status $s)"; st=1; fi; }
# refuse NAME PATTERN COMMAND...   the command must end with a status other than 0, print PATTERN, and end with RESULT False
refuse() { n="$1"; pat="$2"; shift 2; "$@" > "out/$n.log" 2>&1; s=$?
  if [ $s -eq 2 ] && grep -q "$pat" "out/$n.log" && [ "$(tail -1 "out/$n.log")" = "RESULT False" ]; then echo "refused  $n"; else echo "FAILED   $n: control not refused (status $s)"; st=1; fi; }
step   first_onehole "RESULT True" out/onehole $GRID
step   second_onehole "RESULT True" "$PY" second/onehole.py $GRID
for f in first second; do [ "$(grep -c '=> PROVED' out/${f}_onehole.log)" = 15 ] || { echo "FAILED   ${f}_onehole: not 15 bounds"; st=1; }; done
refuse control_first_onehole "NOT PROVED" out/onehole 400:-16310
refuse control_second_onehole "NOT PROVED" "$PY" second/onehole.py 400:-16310
S="0.35 0.4 0.45 0.5 0.6 0.75 1"; M="0.4 0.45 0.5 0.6 0.75 1"; B="1.4 2 3 4 6 9 13"; : > out/pairs.txt
pr() { n="pair_$1_$2_$3"; out/pair "$@" > "out/$n.log" 2>&1; s=$?; if [ $s -eq 0 ] && grep -q '^RESULT done' "out/$n.log"; then grep '^PAIR' "out/$n.log" >> out/pairs.txt; echo "computed $n"; else echo "FAILED   $n"; st=1; fi; }
pr p 11 1 0.3 $S; pr p 9 1 1.4 2 3; pr d 11 1 $S; pr d 9 1 $B; pr d 11 0 $M; pr d 9 0 $B; pr d 11 -1 $M; pr d 9 -1 $B
step   first_cover "RESULT True" "$PY" first/cover.py out/pairs.txt
refuse control_cover_gap "MISSING GRID POINTS" "$PY" first/cover.py out/pairs.txt drop d -1 1.4
refuse control_cover_lower "smallest margin -" "$PY" first/cover.py out/pairs.txt lower 0.01
step   second_pair "RESULT True" "$PY" second/pair.py main
step   first_signs "RESULT True" "$PY" first/signs.py
step   second_torus "RESULT True" "$PY" second/torus.py
grep '^TABLE' out/first_cover.log > out/table1; if cmp -s out/table1 logs/table1.txt; then echo "passed   Table 1 of the paper"; else echo "FAILED   Table 1 differs from logs/table1.txt"; st=1; fi
if [ $st -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $st
