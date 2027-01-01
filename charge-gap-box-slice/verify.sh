#!/bin/sh
# Checksums and short runs. Numbers are floating point. Exit 0 = everything as expected.
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; bad=0
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS || bad=1; else shasum -a 256 -c SHA256SUMS || bad=1; fi
run() { echo "== $*"; "$PY" -I -B "$@" || bad=1; }
out=$("$PY" -I -B programs/check_inequalities.py 5 40 2) || bad=1; echo "$out"
echo "$out" | grep -q "violations {'pointwise': 0, 'surface': 0, 'products': 0, 'slice': 0, 'convex': 0}" || { echo "VIOLATION inside the range"; bad=1; }
out=$("$PY" -I -B programs/check_inequalities.py 6 40 6) || bad=1; echo "control outside the range (must fail):"; echo "$out"
echo "$out" | grep -q "violations {'pointwise': 0," && { echo "CONTROL DID NOT FAIL"; bad=1; }
run programs/second_check.py 21 40 2
run programs/staggered_field_example.py check
run programs/staggered_field_example.py det 24 0 4,8
run programs/slice_bound.py ladder 5
[ $bad = 0 ] && echo "ALL AS EXPECTED" || echo "SOMETHING FAILED"
exit $bad
