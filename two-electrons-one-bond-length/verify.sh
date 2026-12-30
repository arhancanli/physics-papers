#!/bin/sh
# sh verify.sh        : everything except the long integral runs, of which one distance and a part of one matrix are repeated (about fifteen minutes, one thread, below 300 MB)
# sh verify.sh full   : also all integrals, for the 49 short distances and the ten families (about six to eight hours, one thread, below 700 MB)
# PY selects the interpreter (needs numpy and python-flint). Rewrites logs/.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; mkdir -p ../logs; L=../logs; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
run() { log=$L/$1.log; shift; "$PY" -B "$@" > "$log" 2>&1; tail -n 1 "$log"; }
if [ "$1" = full ]; then
  for k in a_points b_points a_second b_second; do echo "# complete run" > $L/$k.log; done
  for f in data/coef/h2_*.json; do n=${f##*h2_}; n=${n%.json}; m=$(echo $n | sed 's/^0*//')
    "$PY" -B h2_one.py cert $m $f "$T/a" | tail -n 1 | tee -a $L/a_points.log; "$PY" -B h2_engine_B.py data/h2_points.jsonl data/coef $m | grep "^RESULT B n=" | tee -a $L/b_points.log; done
  for f in data/coef/h2s_*.json; do n=${f##*h2s_}; n=${n%.json}; m=$(echo $n | sed 's/^0*//')
    "$PY" -B h2_one.py cert2 $m $f "$T/a" | tail -n 1 | tee -a $L/a_second.log; "$PY" -B h2_engine_B.py data/h2_grid_second.jsonl data/coef $m | grep "^RESULT B second" | tee -a $L/b_second.log; done
  echo "# complete run" > $L/a_matrices.log
  for i in 01 02 03 04 05 06 07 08 09 10; do
    for k in 0 1 2 3; do MEMLIM=2e9 "$PY" -B engine_M.py data/fam/fam$i.json $k 4 "$T/fam${i}_$k.jsonl" | tail -n 1 | tee -a $L/a_matrices.log; done
    MEMLIM=2e9 "$PY" -B engine_M.py data/fam/ion$i.json 0 1 "$T/ion${i}_0.jsonl" | tail -n 1 | tee -a $L/a_matrices.log; done
  mv "$T"/fam*.jsonl "$T"/ion*.jsonl data/mat/
else
  run a_one_point h2_one.py cert 89 data/coef/h2_089.json "$T/a"
  run b_one_point h2_engine_B.py data/h2_points.jsonl data/coef 89
fi
MEMLIM=5e8 "$PY" -B engine_M.py data/fam/fam01.json 2 6 "$T/part.jsonl" | tail -n 1
run a_matrix_check matrix_check.py "$T/part.jsonl" fam01
TOP=14.05; export TOP
run a_middle    mid_A.py data/fam data/mat 10 09 08 07 06 05 04 03 02 01
mkdir -p "$T/lev"; run b_middle_levels levels_mid_B.py "$T/lev"
IDS="10 09 08 07 06 05 04 03 02 01"
run b_middle    mid_R.py run data/fam data/nodR "$T/lev" data/qs.json $IDS
MEMLIM=5e8 "$PY" -B engine_R.py data/fam/fam01.json data/qs.json 3 "$T/node.jsonl" | tail -n 1
: > $L/ab_check.log; for i in $IDS; do "$PY" -B compare_AB.py data/fam data/mat $i data/nodR/rB${i}_00.jsonl data/qs.json >> $L/ab_check.log 2>&1; done; "$PY" -B compare_AB.py data/fam data/mat 01 "$T/node.jsonl" data/qs.json >> $L/ab_check.log 2>&1; tail -n 1 $L/ab_check.log
run a_signs     h2_signs_A.py data/h2_points.jsonl data/h2_grid_second.jsonl
run b_signs     h2_signs_B.py data/h2_points.jsonl data/h2_grid_second.jsonl
run b_levels    h2_levels_B.py data/h2_points.jsonl data/h2_grid_second.jsonl
run a_gap       gap_A.py
run b_gap       gap_B.py
run a_large     large_A.py "$T/ab.json" 1/10 14 15
run b_large     large_B.py data/large_ab.json 14 15
run b_large_test large_B_test.py data/large_ab.json
run controls    controls.py
"$PY" -B summary.py $L
