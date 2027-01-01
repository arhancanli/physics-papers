#!/bin/bash
# Checks the file list and runs the four programs (numpy, below 300 MB, one to two minutes). Usage: PY=python3 bash verify.sh
cd "$(dirname "$0")" || exit 1; PY=${PY:-python3}
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); bad=0
run() { n=$1; shift; "$PY" -I -B "programs/$n.py" "$@" > "$T/$n.log" 2>&1 || bad=1; tail -1 "$T/$n.log"; if diff "programs/logs/$n.log" "$T/$n.log" >/dev/null; then echo "$n: same output as stored"; else echo "$n: some digits differ from the stored output (may depend on the machine); the verdict is the line above"; fi; }
run constants; run materials; run check 1 3000; run finite_band
[ $bad = 0 ] && echo "VERIFIED" || echo "NOT VERIFIED"; exit $bad
