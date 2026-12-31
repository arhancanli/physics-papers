#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of the paper: some minutes, one thread, below 280 MB.
# Needs numpy, scipy, mpmath and matplotlib. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for p in curve models channels chord_search ratio strong eliashberg eliashberg2 data; do "$PY" -B "$H/$p.py" > "$O/$p.log" 2>&1 || bad "$p"; if grep -qE "Traceback|nan" "$O/$p.log"; then bad "$p"; fi; echo "finished: $p"; done
"$PY" -B "$H/figure.py" "$O" > "$O/figure.log" 2>&1 || bad figure
"$PY" -B "$H/check.py" "$O" > "$O/check.log" 2>&1 || bad check
cat "$O/check.log"; [ "$(grep -c '^CONTROL.*: refused' "$O/check.log")" = 4 ] || bad "controls"
if grep -qE "ACCEPTED|FAIL" "$O/check.log"; then bad "a control was accepted or a test failed"; fi
tail -1 "$O/check.log" | grep -q "^RESULT ok" || bad "check"; echo "RESULT ALL PASSED"
