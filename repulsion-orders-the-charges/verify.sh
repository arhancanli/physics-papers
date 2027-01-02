#!/bin/sh
# Short check, below 5 minutes and 300 MB: cover of the region, tests of the building blocks, the three stored certificates, the boxes at the tip, the thinnest boxes and the boxes of the table in the paper again with all three programs, boxes that must be refused.
# Needs a C++17 compiler and Python 3 with numpy, scipy and python-flint. PYTHON=... chooses the interpreter, RUN=... is a command put in front of every program.
# "./verify.sh all" computes all 914 boxes again with all three programs: about 20 minutes, 55 minutes and an estimated 1 hour (program 3 has not yet been run on all boxes), at most two threads.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0; T=$(mktemp -d); export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 GMIN=0.3 ORD=0.4
"${CXX:-c++}" -std=c++17 -O2 -ffp-contract=off -pthread -o "$T/cert2" cert2.cpp || { echo "cert2.cpp not compiled"; exit 1; }
run() { n="$1"; w="$2"; shift 2; $RUN "$@" > "logs/$n.log" 2>&1 || bad=1; if grep -qE "$w" "logs/$n.log"; then echo "$n: passed"; else echo "$n: FAILED"; bad=1; fi; }
boxes() { # LIST NUMBER NAME : all three programs on the list, results in logs/NAME_1.txt, _2, _3
  rm -f "logs/$3_1.txt" "logs/$3_2.txt" "logs/$3_3.txt"; $RUN "$P" -B cert1.py 8 "$1" 0 "$2" "logs/$3_1.txt" > "logs/$3.log" 2>&1; $RUN "$T/cert2" 8 "$1" 0 "$2" "logs/$3_2.txt" 2 >> "logs/$3.log" 2>&1; $RUN "$P" -B cert3.py "$1" - > "logs/$3_3.txt" 2>> "logs/$3.log"; }
run cover "RESULT tiling OK" "$P" -B tiling.py 4 boxes.txt
run test_ring "RESULT .*OK" "$P" -B test_ring.py
run test3 "RESULT test3 OK" "$P" -B test3.py
run stored "RESULT summary OK" "$P" -B summary.py boxes.txt logs/all_boxes_program1.txt logs/all_boxes_program2.txt
run stored3 "RESULT summary OK" "$P" -B summary.py boxes3.txt logs/boxes_program3.txt
ns=$(grep -vc '^#' short.txt); nt=$(grep -vc '^#' table.txt); nr=$(grep -vc '^#' refuse.txt)
boxes short.txt "$ns" short; run short_summary "RESULT summary OK" "$P" -B summary.py short.txt logs/short_1.txt logs/short_2.txt logs/short_3.txt
boxes table.txt "$nt" table; run table_summary "RESULT summary OK" "$P" -B summary.py table.txt logs/table_1.txt logs/table_2.txt logs/table_3.txt
boxes refuse.txt "$nr" refuse; for i in 1 2 3; do c=$(grep -c ' | FAIL' "logs/refuse_$i.txt"); o=$(grep -c ' | OK' "logs/refuse_$i.txt"); echo "refused by program $i: $c of $nr"; [ "$c" = "$nr" ] && [ "$o" = 0 ] || bad=1; done
run rings "RESULT rings OK" "$P" -B rings.py
if [ "$1" = all ]; then # pieces of 100 boxes, kept in logs/pieces: started again after a stop, it goes on with the first piece that is not finished
  mkdir -p logs/pieces; i=0
  while [ $i -lt 914 ]; do
    grep -v '^#' boxes.txt | sed -n "$((i+1)),$((i+100))p" > "$T/piece"; m=$(grep -c . "$T/piece"); p="logs/pieces/$i"; have() { [ "$(grep -c ' | ' "$1" 2>/dev/null)" = "$m" ]; }
    have "${p}_1" || $RUN "$P" -B cert1.py 8 "$T/piece" 0 "$m" "${p}_1" > "$p.log" 2>&1; have "${p}_2" || $RUN "$T/cert2" 8 "$T/piece" 0 "$m" "${p}_2" 2 >> "$p.log" 2>&1; have "${p}_3" || $RUN "$P" -B cert3.py "$T/piece" - > "${p}_3" 2>> "$p.log"; i=$((i+100)); done
  for k in 1 2 3; do i=0; : > "logs/all_$k.txt"; while [ $i -lt 914 ]; do cat "logs/pieces/${i}_$k" >> "logs/all_$k.txt"; i=$((i+100)); done; done
  run all_summary "RESULT summary OK" "$P" -B summary.py boxes.txt logs/all_1.txt logs/all_2.txt logs/all_3.txt; cat logs/all_summary.log; fi
rm -r "$T"; [ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
