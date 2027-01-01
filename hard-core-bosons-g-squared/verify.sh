#!/bin/sh
# Checksums and short runs. Numbers are floating point. Exit 0 = everything as expected (the controls inside the programs must fail).
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; bad=0
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS || bad=1; else shasum -a 256 -c SHA256SUMS || bad=1; fi
run() { echo "== $*"; "$PY" -I -B "$@" || bad=1; }
run programs/check_slice.py 12 1500
run programs/check_crossings.py
run programs/check_rings.py
run programs/gap_example.py
for s in A B C D E; do run programs/momentum_rule.py $s; done
[ $bad = 0 ] && echo "ALL AS EXPECTED" || echo "SOMETHING FAILED"
exit $bad
