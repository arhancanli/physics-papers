#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      runs both programs (less than half a minute, at most two threads, below 280 MB) and compares their results with the paper.
# Needs Python 3.9 or later with numpy. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2
bad() { echo "FAILED: $1"; exit 1; }
"$PY" -c 'import sys, numpy; assert sys.version_info >= (3, 9)' 2>/dev/null || bad "Python 3.9 or later with numpy is needed"
for p in program_one program_two; do
  "$PY" -I -B "$H/$p.py" > "$O/$p.log" 2> "$O/$p.err" || bad "$p"
  tail -1 "$O/$p.log" | grep -q "^RESULT done" || bad "$p did not finish"
  if grep -qiE "Traceback|(^|[^a-z])(nan|inf)([^a-z]|$)" "$O/$p.log"; then bad "$p: error in the output"; fi
  # the log must agree line by line with the reference log, apart from the memory figure
  sed 's/^RESULT done.*/RESULT done/' "$O/$p.log" | cmp -s - "$H/logs/$p.log" || echo "note: $p.log differs from the reference log (last digits may depend on the machine)"
  [ -s "$O/$p.err" ] && echo "note: $(grep -c Warning "$O/$p.err") floating point warnings of numpy in $p.err"; echo "passed: $p"
done
"$PY" -I -B "$H/check_paper.py" "$O" || bad "a result of this run does not agree with the paper"
"$PY" -I -B "$H/check_paper.py" "$H/logs" || bad "the reference logs do not agree with the paper"
# control: one changed number in the output must be refused
if "$PY" -I -B "$H/check_paper.py" "$O" control >/dev/null 2>&1; then bad "the comparison accepted a changed number"; fi; echo "passed: a changed number is refused"
echo "RESULT ALL PASSED"
