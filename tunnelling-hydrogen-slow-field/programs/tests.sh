#!/bin/sh
# Floating-point tests (no part of any proof). Builds the four C programs in BUILD and writes logs/tests_*.log. A few minutes, below 30 MB.
# GUARD may name a program that is asked before every run (argument: megabytes) and can refuse with a non-zero exit code.
cd "$(dirname "$0")" || exit 1
B=${BUILD:-$(mktemp -d)}; GUARD=${GUARD:-true}; CC=${CC:-cc}; mkdir -p logs
for p in hydrogen3d train1d halfcycle1d twolevel1d; do $CC -O3 -ffast-math -o "$B/$p" $p.c -lm || exit 1; done
run() { $GUARD 30 || { echo "REFUSED $*"; exit 75; }; nice -n 10 "$B/$@"; }
{ for g in 0.5 0.25 0.125; do for F in 0.06 0.05 0.04 0.03; do run hydrogen3d $F $g 0 0.2 0.1 70 60; done; done
  echo "same field with both steps halved:"; run hydrogen3d 0.04 0.25 0 0.1 0.05 70 60; } > logs/tests_hydrogen3d.log || exit 75
{ for a in "0.06 0.5" "0.05 0.5" "0.04 0.5" "0.06 0.35" "0.05 0.35"; do run hydrogen3d $a 1 0.25 0.1 600 80 14; done; } > logs/tests_excited.log || exit 75
{ for F in 0.06 0.045 0.035; do run train1d $F 0.25 1 0.1 0.05 150; done
  for n in 2 3 4 5 6 8 12; do run train1d 0.045 0.25 $n 0.1 0.05 150; done; } > logs/tests_train1d.log || exit 75
{ for g in 0.5 1 1.5; do for F in 0.06 0.045 0.035 0.028; do run halfcycle1d $F $g 0.1 0.05 300 1; done; done
  echo "starting height v* times 1.3:"; run halfcycle1d 0.045 1 0.1 0.05 300 1.3; } > logs/tests_halfcycle1d.log || exit 75
{ for g in 1 1.5 2; do for F in 0.06 0.045 0.035 0.028; do run twolevel1d $F $g 0.1 0.05 300 1; done; done; } > logs/tests_twolevel1d.log || exit 75
echo "TESTS DONE"
