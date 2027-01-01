#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
# Each program contains controls that must fail and ends with ALL AS EXPECTED only if they do.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p ../logs; P="${PYTHON:-python3}"; bad=0
for f in hubbard_table hubbard_clusters two_glues phonon_threshold random_models exact_check; do
  "$P" -B "$f.py" > "../logs/$f.log" 2>&1 || bad=1
  echo "== $f"; cat "../logs/$f.log"
done
[ $bad -eq 0 ] && echo "VERIFIED" || { echo "SOMETHING FAILED"; exit 1; }
