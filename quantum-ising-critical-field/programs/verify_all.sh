#!/bin/bash
# Repeats every step of the proof, the table by cluster size and the tests.  usage: PYTHON=python3 bash verify_all.sh [PART ...]
# Parts: sums build tests integrals p1 p2a p2b p2c p2d final table controls   (no argument: all, in this order)
# Needs a C++17 compiler (clang++ or g++), Python 3 with numpy, scipy, python-flint and mpmath; about 1.5 GB of memory, two threads.
set -u; cd "$(dirname "$0")"; PY="${PYTHON:-python3}"; CXX="${CXX:-clang++}"; OUT="${OUT:-out}"; mkdir -p "$OUT"; P1="$PWD/$OUT/prog1"; [ "${OUT#/}" != "$OUT" ] && P1="$OUT/prog1"
export OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 OPENBLAS_NUM_THREADS=2
fail(){ echo "STOP: $1"; exit 1; }
run(){ case $1 in
 sums) (cd .. && shasum -a 256 -c SHA256SUMS --quiet) || fail "checksums"; echo "checksums agree";;
 build) "$CXX" -O3 -march=native -std=c++17 -pthread -fsanitize=signed-integer-overflow -fsanitize-trap=signed-integer-overflow prog1.cpp -o "$P1" 2>/dev/null || "$CXX" -O3 -march=native -std=c++17 -pthread -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error prog1.cpp -o "$P1" || fail "compiler"; echo "prog1 built, signed overflow traps";;
 tests) "$PY" -I -B small_tests.py "$P1" | tee "$OUT/small_tests.log"; grep -q "ALL PASSED" "$OUT/small_tests.log" || fail tests;;
 integrals) { "$PY" -I -B integrals1.py; "$PY" -I -B integrals2.py; } | tee "$OUT/integrals.log"; [ "$(grep -c ': PROVED' "$OUT/integrals.log")" = 5 ] || fail integrals;;
 p1) "$PY" -I -B clusters.py square25:3.249:f cube25:5.39:f square25:2.79 ball25:5.01 | "$P1" > "$OUT/facts1.txt" || fail "program 1"; "$PY" -I -B bounds1.py < "$OUT/facts1.txt" | tee "$OUT/program1.log";;
 p2a) "$PY" -I -B prog2.py square25:3.249:f | tee "$OUT/program2a.log";;
 p2b) "$PY" -I -B prog2.py cube25:5.39:f | tee "$OUT/program2b.log";;
 p2c) "$PY" -I -B prog2.py square25:2.79 | tee "$OUT/program2c.log";;
 p2d) "$PY" -I -B prog2.py ball25:5.01 | tee "$OUT/program2d.log";;
 final) "$PY" -I -B final.py "$OUT"/integrals.log "$OUT"/program1.log "$OUT"/program2[abcd].log | tee "$OUT/final.log"; grep -q "ALL INEQUALITIES HOLD" "$OUT/final.log" || fail final;;
 table) "$PY" -I -B table.py "$P1" | tee "$OUT/table.log"; grep -q "ALL ROWS CONFIRMED" "$OUT/table.log" || fail table;;
 controls) bash controls.sh "$PY" "$P1" | tee "$OUT/controls.log"; grep -q "ALL REFUSED" "$OUT/controls.log" || fail controls;;
 *) fail "unknown part $1";; esac; }
[ $# = 0 ] && set -- sums build tests integrals p1 p2a p2b p2c p2d final table controls
for p in "$@"; do echo "== part $p"; run "$p"; done; echo "PARTS DONE: $*"
