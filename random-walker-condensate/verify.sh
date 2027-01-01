#!/bin/bash
# Checks the file list, runs the two Python programs (Python 3 with numpy and scipy), builds the Monte Carlo program and tests it
# against an exact ring of 8 sites. About one minute, below 280 MB. Usage: bash verify.sh      (PYTHON=... CC=... to choose)
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); bad=0; P="${PYTHON:-python3}"
"$P" -B programs/exact.py || bad=1
"$P" -B programs/bound.py || bad=1
"${CC:-cc}" -O2 -w -o "$T/sse" programs/sse.c -lm && "$T/sse" 8 1 1 1 0.2 4 10 3 "$T/ring.txt" && "$P" -B programs/exact.py "$T/ring.txt" || bad=1
[ $bad = 0 ] && echo "VERIFY: all passed" || echo "VERIFY: something failed"
exit $bad
