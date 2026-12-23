#!/bin/bash
# Verifies the certificate in short parts. usage: ./verify_all.sh [part ...]   parts: sums build p1 p2 p3 lower altered small ; no argument = all
# needs: a C++17 compiler (CXX, default c++), python3 (PY) with numpy and python-flint. One process at a time, about 600 MB.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; CXX=${CXX:-c++}; O=${OUT:-./out}; mkdir -p "$O"; R=$(cat ../certificate/R); LOWER="15770/10000 15558/10000"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
bad=0; say() { echo "$1 : $2"; [ "$2" = PASSED ] || bad=1; }
gunzip -c ../certificate/cert.txt.gz > "$O/cert.txt" || exit 1   # always unpacked anew, so an old file is never used
for part in ${@:-sums build p1 p2 p3 lower altered small}; do case $part in
sums) (cd .. && shasum -a 256 -c SHA256SUMS > /dev/null 2>&1) && say "checksums" PASSED || say "checksums" FAILED;;
build) $CXX -O2 -std=c++17 -ffp-contract=off prog2.cpp -o "$O/prog2" && $CXX -O2 -std=c++17 prog3.cpp -o "$O/prog3" && say "build" PASSED || say "build" FAILED;;
p1) $PY prog1.py "$O/cert.txt" $R > "$O/program1.log" 2>&1 && say "program 1" PASSED || say "program 1" FAILED; tail -1 "$O/program1.log";;
p2) "$O/prog2" "$O/cert.txt" $R > "$O/program2.log" 2>&1 && say "program 2" PASSED || say "program 2" FAILED; tail -1 "$O/program2.log";;
p3) { "$O/prog3" "$O/cert.txt" "$O/poly.bin" && $PY prog3.py "$O/cert.txt" "$O/poly.bin" $R; } > "$O/program3.log" 2>&1 && say "program 3" PASSED || say "program 3" FAILED; tail -1 "$O/program3.log";;
lower) : > "$O/lower.log"; ok=PASSED # the same multipliers with a smaller r must be refused by all programs
  for r in $LOWER; do $PY alter.py "$O/cert.txt" "$O/a.txt" r ${r%/*} ${r#*/} > /dev/null
    $PY prog1.py "$O/a.txt" $r >> "$O/lower.log" 2>&1; [ $? = 1 ] || ok=FAILED; "$O/prog2" "$O/a.txt" $r >> "$O/lower.log" 2>&1; [ $? = 1 ] || ok=FAILED; done
  "$O/prog3" "$O/cert.txt" "$O/poly.bin" >> "$O/lower.log" 2>&1 || ok=FAILED
  $PY prog3.py "$O/cert.txt" "$O/poly.bin" $LOWER >> "$O/lower.log" 2>&1; [ $? = 1 ] || ok=FAILED
  [ "$(grep RESULT "$O/lower.log" | grep -c REFUSED)" = "$(grep -c RESULT "$O/lower.log")" ] || ok=FAILED; say "smaller r refused" $ok; grep RESULT "$O/lower.log" | cut -c1-110;;
altered) : > "$O/altered.log"; ok=PASSED
  for n in $($PY alter.py --list); do $PY alter.py "$O/cert.txt" "$O/a.txt" $n 15558 10000 >> "$O/altered.log"
    $PY prog1.py "$O/a.txt" $R > "$O/t" 2>&1; [ $? = 1 ] && grep -q "RESULT.*REFUSED" "$O/t" || ok=FAILED; grep RESULT "$O/t" >> "$O/altered.log"
    "$O/prog2" "$O/a.txt" $R > "$O/t" 2>&1; [ $? = 1 ] && grep -q "RESULT.*REFUSED" "$O/t" || ok=FAILED; grep RESULT "$O/t" >> "$O/altered.log"; done; rm -f "$O/t" "$O/a.txt"; say "altered certificates refused" $ok; grep -c REFUSED "$O/altered.log";;
small) $PY small_tests.py > "$O/small_tests.log" 2>&1 && say "small exact tests" PASSED || say "small exact tests" FAILED; tail -1 "$O/small_tests.log";;
*) echo "unknown part $part"; bad=1;; esac; done
[ $bad = 0 ] && echo "ALL REQUESTED PARTS PASSED" || { echo "SOMETHING FAILED"; exit 1; }
