#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of Sections 5 and 6: a few minutes, one thread, below 280 MB.
# Needs numpy, scipy and python-flint. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd)
export OUT="$O" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { log=$1; shift; "$PY" -B "$H/$1.py" "${@:2}" > "$O/$log.log" 2>&1 || bad "$log"; if grep -qE "Traceback|nan" "$O/$log.log"; then bad "$log"; fi; echo "finished: $log"; }
run cert_b cert_b 60 30; run cert_a cert_a 44 24
run c_exch cert_b 60 30 exch; run c_shell cert_b 60 30 shell; run c_3j cert_a 30 14 3j     # damaged on purpose, judged by check.py
run shells shells; run atoms atoms 10,18,20,24,29,30,36,42,47,54,80; run shift shift 13,18,20,24,29,36,42,47,54
run crosscheck crosscheck 18 29 42 54 80
run tfmodel tfmodel 20:2000 29:2000 42:2000 80:2000 300:2000 1000:2000 10000:2000 100000:1800
run check check
[ "$(grep -c '^CONTROL.*: refused$' "$O/check.log")" = 5 ] || bad "controls"
if grep -qE "ACCEPTED|FAIL" "$O/check.log"; then bad "a control was accepted or a test failed"; fi
tail -1 "$O/check.log" | grep -q "^RESULT ok" || bad "check"
grep -E "^(ok|CONTROL)" "$O/check.log"; echo "RESULT ALL PASSED"
