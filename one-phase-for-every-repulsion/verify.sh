#!/bin/sh
# Short check, a few minutes, below 280 MB: cover, rule for all 1506 lines, the thinnest cells with two programs, corners and random cells, large U, controls.
# "./verify.sh all" also checks every cell with both programs (about 15 minutes for B, 10 for C) and makes the certificate again with program A (about 4 minutes; needs python-flint).
# Needs a C++ compiler and Python 3 with numpy, scipy and mpmath. PYTHON=... chooses the interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
P="${PYTHON:-python3} -B"; T=$(mktemp -d); L="$T/logs"; mkdir "$L"; bad=0; export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2
"${CXX:-c++}" -O3 -march=native -std=c++17 -o "$T/corners" corners.cpp || "${CXX:-c++}" -O3 -std=c++17 -o "$T/corners" corners.cpp || { echo "corners.cpp not compiled"; exit 1; }
run() { n="$1"; w="$2"; shift 2; $RUN "$@" > "$L/$n.log" 2>&1 || bad=1; grep RESULT "$L/$n.log"; grep -qE "$w" "$L/$n.log" || { echo "MISSING: $w"; bad=1; }; grep -qE "FAIL|Traceback|WRONG|REFUSED" "$L/$n.log" && bad=1; }
# a control counts only if the program itself says FAIL: a program that did not start or broke off is no refusal
refuse() { n="$1"; shift; if $RUN "$@" > "$L/$n.log" 2>&1; then echo "$n: accepted, WRONG"; bad=1; elif grep -q "RESULT.*FAIL" "$L/$n.log"; then echo "$n: refused, as it must be"; else echo "$n: did not run, WRONG"; bad=1; fi; }
run cover1 "1506 lines, .* holes 0, double lines 0, malformed lines 0, .* OK" $P third.py cover cells.txt 0 320 0 1/4
run cover2 "1506 lines, .* holes 0, double lines 0, malformed lines 0, .* OK" $P third.py cover cells.txt 13/4 320 0 45/128
run cover3 "1506 cells, .* holes 0, double lines 0, .* OK" "$T/corners" cover cells.txt 320 .25
run rule "1506 lines read, 1506 accepted, 0 refused, .* OK" $P third.py rule cells.txt
run thin_B "cells 62 to 100: wrong 0, .* OK" "$T/corners" cells cells.txt 62 100
run large_B "cells 1494 to 1506: wrong 0, .* OK" "$T/corners" cells cells.txt 1494 1506
run cells_C "64 cells, own floor reached in 64, line literally confirmed 64, .* OK" $P third.py cells cells.txt 0 3 11 65:67 69:72 74:76 78:80 82:84 86:88 90:92 94:96 120 128 137 146 200 256 311 333 388 420 444 477 512 555 590 640 666 700 741 777 801 850 888 910 950 999 1023 1070 1111 1150 1199 1234 1290 1333 1380 1420 1455 1475 1494:1498 1503 1505
run half_B "half-line B floor 0.6941/U for U >= 320 OK" "$T/corners" half 320 1.8 0 .06 .12 .16 .195 .2225 .25 .28 .31 .3322 .3515625
run half_C "10 strips, refused 0, smallest floor 0.694.* OK" $P third.py half 320 9/5 0 .06 .12 .16 .195 .2225 .25 .28 .31 .3322 .3515625
run controls_C "wrong 0, .* OK" $P third.py controls cells.txt
run damage_B "damage 6 of 6 refused OK" "$T/corners" damage cells.txt 71
run ed "gap below the floor: 0; .* OK" $P ed.py 2 3
refuse empty_file_B "$T/corners" cells /dev/null
refuse no_strip_B "$T/corners" half 320 1.8 .25
refuse empty_file_C $P third.py cover /dev/null 0 320 0 1/4
refuse unproved_region_C $P third.py cover cells.txt 0 320 0 45/128
if [ "$1" = all ]; then
  for i in 0 1 2 3 4 5 6 7 8 9; do a=$((i*150)); b=$((a+150)); [ $i = 9 ] && b=1506
    run all_B_$i "cells $a to $b: wrong 0, .* OK" "$T/corners" cells cells.txt $a $b
    run all_C_$i "$((b-a)) cells, own floor reached in $((b-a)), line literally confirmed $((b-a)), .* OK" $P third.py cells cells.txt $a:$b
  done
  run again_A "blocks 44 cells 1506 not closed 0 OK" $P spectral.py make plan.txt "$T/again.txt"
  if cmp -s "$T/again.txt" cells.txt; then echo "program A makes the same file again"; else echo "program A makes a file that differs in some digits: checked by the rule instead"; run again_rule "1506 accepted, 0 refused, .* OK" $P third.py rule "$T/again.txt"; fi
  run half_A "half-line A floor 0.6941/U for U >= 320 OK" $P half.py 320 1.8 all
fi
rm -r "$T"; [ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
