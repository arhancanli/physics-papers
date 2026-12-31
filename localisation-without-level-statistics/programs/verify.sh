#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all tests of Section 8: a few minutes, one thread, below 280 MB.  Needs numpy.
# The last line must be RESULT ALL PASSED.  This does not verify the proofs, nor the preprint on which they rest.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; shift; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run gap; run decouple; run spots 3000; run scales
# controls inside the programs: damaged statements must be refused, and none of the controls may be missing
for z in gap:3 decouple:3 spots:3 scales:3; do [ "$(grep -c '^CONTROL.*: refused' "$O/${z%:*}.log")" = "${z#*:}" ] || bad "controls of ${z%:*}"; done
grep -lE "ACCEPTED|^FAIL" "$O"/gap.log "$O"/decouple.log "$O"/spots.log "$O"/scales.log && bad "a control was accepted or a test failed"
echo "passed: controls"; echo "RESULT ALL PASSED"
