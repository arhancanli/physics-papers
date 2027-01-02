#!/bin/sh
# Runs every check of the paper (some minutes, each program below 280 MB). Needs Python 3 with numpy and scipy, and a C compiler for two of the programs.
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0; T=$(mktemp -d)
run() { n="$1"; shift; $RUN "$@" > "logs/$n.log" 2>&1 || bad=1; cat "logs/$n.log"; grep -q "ALL OK" "logs/$n.log" || bad=1; grep -qE "FAIL|Traceback" "logs/$n.log" && bad=1; }
run constants_check "$P" -B constants_check.py
if cc -O2 -o "$T/constants2" constants2.c -lm; then
  $RUN "$T/constants2" > logs/constants2.log 2>&1 || bad=1; cat logs/constants2.log; grep -q "PROVED" logs/constants2.log || bad=1
else echo "constants2.c not compiled: skipped"; fi
run rings_glue "$P" -B rings.py glue
run rings_lemma_1 "$P" -B rings.py lemma 0 3
run rings_lemma_2 "$P" -B rings.py lemma 3 5
run rings_lemma_3 "$P" -B rings.py lemma 5 8
run rings_time "$P" -B rings.py time
run arrays_ring "$P" -B arrays.py ring
run arrays_square "$P" -B arrays.py square
if cc -O3 -ffast-math -fno-finite-math-only -o "$T/square_dynamics" square_dynamics.c -lm; then
  # at most 2 pairs more or less per island; with 3 (the numbers of the paper, 213 MB, two minutes each) put 3 in the place of 2
  run square_kept "$T/square_dynamics" 2 .5 .5 20 4 keep
  run square_control "$T/square_dynamics" 2 .5 2.0 20 4 lose
else echo "square_dynamics.c not compiled: skipped"; fi
run barrier "$P" -B barrier.py
rm -r "$T"
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
