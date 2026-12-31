#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all tests of the paper: about five minutes, one thread, below 100 MB. Needs numpy.
# These programs test finite statements on small systems; they do not verify the proofs. The last line must be RESULT ALL PASSED.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; shift; "$PY" -I -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run counts 1 20000
run series 9
run laws 7 8
run reflection
# controls: false statements that must fail (counted again here, outside the programs)
[ "$(grep '^CONTROL' "$O/counts.log" | grep -vc 'violations 0$')" = 9 ] || bad "controls of counts"
[ "$(grep '^CONTROL' "$O/laws.log" | grep -vc 'violations 0$')" = 2 ] || bad "controls of laws"
grep -q 'controls that fail 3 of 3' "$O/laws.log" || bad "controls of laws, part 1"
[ "$(grep '^CONTROL' "$O/reflection.log" | grep -vc 'violations 0$')" = 3 ] || bad "controls of reflection"
grep -v '^CONTROL' "$O/counts.log" "$O/laws.log" "$O/reflection.log" | grep -E 'violations [1-9]' && bad "violations"
echo "passed: controls"
echo "RESULT ALL PASSED"
