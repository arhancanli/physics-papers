#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER     some minutes, one thread, below 280 MB; needs numpy, scipy, mpmath. The last line must be RESULT ALL PASSED.
# SIX=1 bash verify.sh PYTHON OUTFOLDER      also the ring with six sites. This tests numbers and single steps; it does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; mkdir -p "${2:?outfolder}" || exit 1; O=$(cd "$2" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
py() { n=$1; c=$2; shift 2; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok$" || bad "$n"; [ "$(grep -c '^CONTROL.*: refused$' "$O/$n.log")" = "$c" ] || bad "controls of $n"
  if grep -qE "ACCEPTED|FAIL|Traceback|(^|[^a-z])nan([^a-z]|$)" "$O/$n.log"; then bad "$n: a control was accepted or a test failed"; fi; echo "passed: $n, $(grep -c '^TEST' "$O/$n.log") tests, $c controls refused"; }
py coefficient 3; py coefficient2 1
# the two programs for the second order must agree
paste -d' ' <(grep '^COMPARE' "$O/coefficient.log") <(grep '^COMPARE' "$O/coefficient2.log") | awk '{n++; d=$5-$10; if(d<0)d=-d; if($2!=$7||$3!=$8||$4!=$9||d>2e-5)b=1; printf "two programs, kappa=%s Lambda=%s b=%s: %s %s\n",$2,$3,$4,$5,$10} END{exit (n==3&&!b)?0:1}' || bad "the two programs disagree"
py masses 2; py lemmas 6; py ring 2 ${SIX:+6}; py size 1; echo "RESULT ALL PASSED"
