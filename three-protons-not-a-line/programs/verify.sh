#!/bin/sh
# usage: sh verify.sh PYTHON OUTFOLDER [full | stored | group K N | join FOLDER ...]
#   PYTHON needs numpy and python-flint; a C++17 compiler (CXX, default c++); THREADS (default 2). Up to about 700 MB of memory.
#   OUTFOLDER must be new or empty; the script deletes nothing.
# without option: all records are examined again, all one-electron levels are certified again, three nodes are computed from the beginning (the matrices of the other nodes are read from the records)
# full:           all 146 nodes from the beginning (search of the trial functions, both programs), then the covering with these new records
# stored:         as full, but the trial functions are read from records/functions
# group K N:      only the K-th of N groups of the nodes, from the beginning;   join FOLDER ...: the output folders of all N groups together, and everything else: the same as full on several machines or sessions
PY=${1:-python3}; OUT=${2:-three_protons_out}; case "$PY" in /*) ;; */*) PY=$PWD/$PY;; esac
MODE=${3:-short}; K=$4; NG=$5; FROM=""
case "$MODE" in short|full|stored) ;; group) [ "$K" -ge 1 ] && [ "$K" -le "$NG" ] || { echo "group K N"; exit 1; };; join) shift 3; for f in "$@"; do FROM="$FROM $(cd "$f" && pwd)" || exit 1; done;; *) echo "unknown option $MODE"; exit 1;; esac
mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || exit 1; cd "$(dirname "$0")" || exit 1; HERE=$PWD
[ -z "$(ls "$OUT")" ] || { echo "the output folder is not empty: choose a new one"; echo "RESULT FAILED"; exit 1; }
CXX=${CXX:-c++}; TH=${THREADS:-2}; SC=$OUT/bin; export SC OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; mkdir -p "$SC" "$OUT/tables"; bad=0
step() { name=$1; want=$2; shift 2; t0=$(date +%s); "$@" > "$OUT/$name.log" 2>&1; rc=$?; last=$(tail -n 1 "$OUT/$name.log"); echo "$name ($(( $(date +%s)-t0 )) s): $last"
  [ $rc = 0 ] || { bad=1; echo "  FAILED: $name"; return; }; case "$last" in "$want"*) ;; *) bad=1; echo "  FAILED: $name";; esac; }
step checksums "RESULT checksums: OK" "$PY" -B checksums.py
F="-O3 -fno-math-errno -ffp-contract=off -std=c++17 -pthread"
compile() { for d in 1 2; do $CXX $F -DD=$d -o "$SC/a_form$d" a_form.cpp && $CXX $F -DD=$d -o "$SC/b_form$d" b_form.cpp || return 1; done; $CXX $F -o "$SC/a_levels" a_levels.cpp && echo "RESULT compiled"; }
step compile "RESULT compiled" compile
if [ "$MODE" = group ]; then
  step nodes "RESULT node: nodes" "$PY" -B node.py records/cover.json $TH "$OUT" "$K/$NG"
  [ $bad = 0 ] && echo "RESULT GROUP $K OF $NG PASSED" || { echo "RESULT FAILED"; exit 1; }; exit 0; fi
tables() { ( cd "$OUT/tables" && for g in gen_a_boys gen_a_gauss gen_b_boys; do "$PY" -B "$HERE/$g.py" || exit 1; done ) || return 1; for h in boystab.h gausstab.h f012.h; do cmp "$OUT/tables/$h" $h || return 1; done; echo "RESULT tables: OK"; }
step tables "RESULT tables: OK" tables
step constants_a "RESULT constants OK" "$PY" -B constants_a.py
step constants_b "RESULT tail bound checked" "$PY" -B constants_b.py
step triangle "RESULT triangle: E <= -1.343606 OK" "$PY" -B triangle.py records/triangle.txt $TH
step levels "RESULT levels: OK" "$PY" -B levels_all.py records/cover.json records/A.jsonl records/B.jsonl
join() { for f in $FROM; do cat "$f/A.jsonl" >> "$OUT/A.jsonl" && cat "$f/B.jsonl" >> "$OUT/B.jsonl" || return 1; for g in "$f"/function_*.txt; do [ ! -f "$g" ] || cp "$g" "$OUT/" || return 1; done; done; ls "$OUT" | grep -c '^function_'; echo "RESULT join: OK"; }
case "$MODE" in
short)  step nodes "RESULT node: nodes 3, failed 0" "$PY" -B node.py records/cover.json $TH "$OUT" "88,100;185,1290;320,1290";;
full)   step nodes "RESULT node: nodes 146, failed 0" "$PY" -B node.py records/cover.json $TH "$OUT" all;;
stored) step nodes "RESULT node: nodes 146, failed 0" "$PY" -B node.py records/cover.json $TH "$OUT" all records/functions;;
join)   step join "RESULT join: OK" join; mkdir -p "$OUT/again"       # and as a test of the option stored: two nodes with the functions that the groups have found
        step nodes "RESULT node: nodes 2, failed 0" "$PY" -B node.py records/cover.json $TH "$OUT/again" "40,68;180,310" "$OUT";;
esac
for r in A B; do for p in 1 2; do step cover_${p}_$r "RESULT cover: COMPLETE" "$PY" -B cover_$p.py records/cover.json records/$r.jsonl; done; done
if [ "$MODE" != short ]; then
  step levels_new "RESULT levels: OK" "$PY" -B levels_all.py records/cover.json "$OUT/A.jsonl" "$OUT/B.jsonl"
  for r in A B; do for p in 1 2; do step cover_${p}_new_$r "RESULT cover: COMPLETE" "$PY" -B cover_$p.py records/cover.json "$OUT/$r.jsonl"; done; done; fi
step cover_3 "RESULT cover_3: COMPLETE" "$PY" -B cover_3.py records/cover.json
step far_1 "RESULT far proton: OK" "$PY" -B far_1.py
step far_2 "RESULT far proton: OK" "$PY" -B far_2.py
step controls "RESULT controls: OK" "$PY" -B controls.py "$PY" "$OUT"
[ $bad = 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED"; exit 1; }
