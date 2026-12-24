#!/bin/sh
# usage: sh programs/verify.sh python3 [logs]     with "logs": only compare the reference logs with the paper
# otherwise: run all programs (about two minutes, below 300 MB, C++ compiler, numpy, scipy) in a new temporary folder and compare them with the paper
set -e
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); TEX=$HERE/../star-lattice-spinons.tex
if [ "$2" = logs ]; then exec "$PY" "$HERE/check_paper.py" "$TEX" "$HERE/logs"; fi
T=$(mktemp -d); echo "output in $T"
c++ -O2 -std=c++17 -o "$T/one" "$HERE/pair_energy_one.cpp"; c++ -O2 -std=c++17 -o "$T/moments" "$HERE/moments.cpp"
"$T/one" 3 3 0 3 > "$T/one_3x3_d3.log"; "$T/one" 3 3 0 16 > "$T/one_3x3_d4.log"; "$T/one" 3 4 0 9 > "$T/one_3x4_d3.log"
"$T/moments" 3 3 0 3 > "$T/moments_3x3_d3.log"
"$PY" "$HERE/defect_triangle.py" > "$T/defect_triangle.log"; "$PY" "$HERE/labels.py" > "$T/labels.log"
"$PY" "$HERE/pair_energy_two.py" 3 3 0 3 > "$T/two_3x3_d3.log"; "$PY" "$HERE/pair_energy_two.py" 3 3 0 16 > "$T/two_3x3_d4.log"
"$PY" "$HERE/check_paper.py" "$TEX" "$T"
