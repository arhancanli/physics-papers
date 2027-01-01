#!/bin/bash
# Checks the file list and runs the six programs (numpy and scipy, about 300 MB, about two to three minutes). Usage: PY=python3 bash verify.sh
cd "$(dirname "$0")" || exit 1; PY=${PY:-python3}
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; T=$(mktemp -d); bad=0
run() { n=$1; shift; "$PY" -I -B "programs/$n.py" "$@" > "$T/$n.log" 2> "$T/$n.err" || { bad=1; tail -2 "$T/$n.err"; }; tail -1 "$T/$n.log"; if diff "programs/logs/$n.log" "$T/$n.log" >/dev/null; then echo "$n: same output as stored"; else echo "$n: some digits differ from the stored output (may depend on the machine); the verdict is the line above"; fi; }
run bandrule; run check_band; run finite_band; run constants; run materials; run check 1 3000
[ $bad = 0 ] && echo "VERIFIED" || echo "NOT VERIFIED"; exit $bad
