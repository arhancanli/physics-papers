#!/bin/sh
# Checks the certificates and runs the controls: about 3 minutes for the cells, 2 for the rest, below 300 MB. Needs a C++ compiler and Python 3 with numpy and mpmath.
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program. "./verify.sh all" also repeats all cells with the second program (20 minutes more).
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0; T=$(mktemp -d); export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${CXX:-c++}" -O3 -march=native -o "$T/check" check.cpp || "${CXX:-c++}" -O3 -o "$T/check" check.cpp || { echo "check.cpp not compiled"; exit 1; }
run() { n="$1"; w="$2"; shift 2; $RUN "$@" > "logs/$n.log" 2>&1 || bad=1; grep RESULT "logs/$n.log"; grep -qE "$w" "logs/$n.log" || bad=1; grep -qE "FAIL|Traceback" "logs/$n.log" && bad=1; }
run box "RESULT box: 40 rows, 6 chains, wrong 0 OK" "$T/check" box box.txt
run ends "RESULT ends OK" "$T/check" ends
run controls "0 of 12 wrong cases pass OK" "$T/check" controls
run cells "RESULT cells: 3202 cells, not closed 0, .* OK" "$T/check" cells cells.txt
grep -q "one level .* De from -10.00000 to 0.25000 without hole, smallest gap bound 0.1190, N >= 32" logs/cells.log || bad=1
grep -q "two levels .* De from 1.09998 to 444.08923 without hole, smallest gap bound 0.0675, N >= 32" logs/cells.log || bad=1
grep -q "for every even N >= 32, below 1/400: yes" logs/cells.log || bad=1
run rings "RESULT rings OK" "$P" -B rings.py "${RINGS:-16}"
part() { $RUN "$P" -B spectra.py "$@" >> logs/spectra.log 2>&1 || bad=1; }
: > logs/spectra.log; part O 10 10 2 2.0078125 2; part D 10 7 -1.03125 -1 2; part O 12 14 1.5 1.501953125 1; part D 14 14 0.09 0.1 5; part O 12 14 0.65625 0.658203125 1; part D 12 12 0.65625 0.658203125 1; part D 10 10 2 2.0078125 1
cat logs/spectra.log; [ "$(grep -c 'CLOSED$' logs/spectra.log)" = 4 ] && [ "$(grep -c 'OPEN$' logs/spectra.log)" = 3 ] || bad=1
if [ "$1" = all ]; then
  : > logs/spectra_again.log; grep -v '^#' pieces.txt | while read m n b lo hi c g; do [ "$g" = 1 ] && g=g || g=; $RUN "$P" -B spectra.py $m $n $b $lo $hi $c $g >> logs/spectra_again.log 2>&1; done
  [ "$(grep -c 'CLOSED$' logs/spectra_again.log)" = 33 ] || bad=1; echo "second program, all cells: $(grep -c 'CLOSED$' logs/spectra_again.log) of 33 pieces closed"
fi
rm -r "$T"; [ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
