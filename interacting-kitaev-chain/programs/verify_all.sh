#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part is independent, uses one thread and less than 600 MB.
#   cluster-a (1 min, needs a C++17 compiler with __int128)   cluster-b (2 min)   controls (1 min)   lengths
#   region-a (1 min)   region-b   exact (1 min)   paper (compares ../logs with the paper; one second)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- cluster-a cluster-b controls lengths region-a region-b exact paper
OUT="${OUT:-${TMPDIR:-/tmp}/kitaev-$$}"; mkdir -p "$OUT" || exit 1; BAD=0; CXX="${CXX:-c++}"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
# rows of the table: g,lam,0,m
POINTS="0.87,0,0,0.03 0.82,0.025,0,0.02 0.785,0.05,0,0.05 0.705,0.1,0,0.055 0.63,0.15,0,0.03 0.555,0.2,0,0.05 0.485,0.25,0,0.05 0.415,0.3,0,0.09 0.355,0.35,0,0.05 0.295,0.4,0,0.075 0.19,0.5,0,0.09 0.105,0.6,0,0.105 0.04,0.7,0,0.14
0.435,0,0,1.115 0.39,0.05,0,1.075 0.35,0.1,0,1.02 0.315,0.15,0,0.96 0.275,0.2,0,0.91 0.24,0.25,0,0.865 0.205,0.3,0,0.82 0.145,0.4,0,0.71 0.095,0.5,0,0.6 0.05,0.6,0,0.5"
report() { tail -1 "$OUT/$1.log"; tail -1 "$OUT/$1.log" | grep -q '^RESULT .*OK$' || { BAD=1; tail -3 "$OUT/$1.err"; }; }
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; report "$n"; }
build() { [ -x "$OUT/cluster_a" ] || "$CXX" -O2 -std=c++17 -o "$OUT/cluster_a" cluster_a.cpp || { echo "no C++ program"; BAD=1; }; }
for part in "$@"; do case $part in
  cluster-a) build; "$OUT/cluster_a" 17 $POINTS > "$OUT/cluster-a.log" 2> "$OUT/cluster-a.err"; report cluster-a;;
  cluster-b) run cluster-b cluster_b.py 17 $POINTS;;
  controls)  build; run controls controls.py "$OUT/cluster_a";;
  lengths)   run lengths-a lengths_a.py; run lengths-b lengths_b.py;;
  region-a)  run region-a region_a.py; run region-a-controls region_a.py controls;;
  region-b)  run region-b region_b.py; run region-b-controls region_b.py controls;;
  exact)     run exact exact_tests.py;;
  figure)    run figure_data figure_data.py;;              # not part of the default run: floating-point data of the figure
  paper)     run paper check_paper.py ../logs;;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
