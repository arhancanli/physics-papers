#!/bin/bash
# Repeats the computer part of the proof, the table, the tests and the controls.  usage: PYTHON=python3 bash verify_all.sh [PART ...]
# Parts: sums build tests   p1a..p1g (program 1)   p2a..p2g (program 2)   table controls controls25      (no argument: all, in this order)
# a..g: J/h = 3.249, 10/3, 7/2, 4, 5, 7, 10. Needs a C++17 compiler and Python 3 with numpy and scipy; at most 0.6 GB of memory (tests and controls: 1.1 GB) and two threads in every part.
set -u; cd "$(dirname "$0")"; PY="${PYTHON:-python3}"; CXX="${CXX:-clang++}"; OUT="${OUT:-out}"; mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"; export OUT; P1="$OUT/flow1"
export OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 OPENBLAS_NUM_THREADS=2
FL="-O3 -march=native -std=c++17 -pthread -fsanitize=signed-integer-overflow"; ROWS=("3.249 0.0037" "10/3 0.317" "7/2 0.887" "4 2.348" "5 4.795" "7 9.1" "10 15")
fail(){ echo "STOP: $1"; exit 1; }
run(){ case $1 in
 sums) (cd .. && shasum -a 256 -c SHA256SUMS --quiet) || fail "checksums"; echo "checksums agree";;
 build) "$CXX" $FL -fsanitize-trap=signed-integer-overflow flow1.cpp -o "$P1" 2>/dev/null || "$CXX" $FL -fsanitize-undefined-trap-on-error flow1.cpp -o "$P1" || fail "compiler"; echo "flow1 built, signed overflow traps";;
 tests) "$PY" -I -B tests.py "$P1" dual spectrum sectors lemmas area rows local programs | tee "$OUT/tests.log"; grep -q "ALL TESTS PASSED" "$OUT/tests.log" || fail tests;;
 p1[a-g]|p2[a-g]) i=$(printf '%s' "${1:2:1}" | tr a-g 0-6); set -- "$1" ${ROWS[$i]}; L="$OUT/$1.log"
   if [ "${1:1:1}" = 1 ]; then "$PY" -I -B clusters.py "square25:$2" | SHIFTS="0,$("$PY" -c "print(round($3*10**6))")" "$P1" > "$OUT/$1.facts" || fail "program 1"; "$PY" -I -B bounds.py < "$OUT/$1.facts" | tee "$L"
   else "$PY" -I -B flow2.py "square25:$2:0,$3" | tee "$L"; fi; [ "$(grep -c ' BELOW 1' "$L")" = 2 ] && ! grep -q NOT "$L" || fail "$1";;
 table) "$PY" -I -B table.py "$OUT"/p[12][a-g].log | tee "$OUT/table.log"; grep -q "ALL ROWS CONFIRMED" "$OUT/table.log" || fail table;;
 controls) bash controls.sh "$PY" "$P1" small | tee "$OUT/controls.log"; grep -q "ALL REFUSED" "$OUT/controls.log" || fail controls;;
 controls25) bash controls.sh "$PY" "$P1" big | tee "$OUT/controls25.log"; grep -q "ALL REFUSED" "$OUT/controls25.log" || fail controls25;;
 *) fail "unknown part $1";; esac; }
[ $# = 0 ] && set -- sums build tests p1a p1b p1c p1d p1e p1f p1g p2a p2b p2c p2d p2e p2f p2g table controls controls25
for p in "$@"; do echo "== part $p"; s=$SECONDS; run "$p"; echo "   part $p: $((SECONDS-s)) s"; done; echo "PARTS DONE: $*"
