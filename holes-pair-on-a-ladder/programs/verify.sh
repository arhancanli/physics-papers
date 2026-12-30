#!/bin/sh
# usage: sh verify.sh PYTHON OUTFOLDER   (numpy, scipy, python-flint; OUTFOLDER may be a relative path). About 20 minutes, up to 1.5 GB for the certificate B_0.50.
PY=${1:-python3}; OUT=${2:-/tmp/ladder_out}; export OUT; mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || exit 1; cd "$(dirname "$0")" || exit 1; bad=0
$PY -B same_b.py > "$OUT/same_b.log" 2>&1; tail -1 "$OUT/same_b.log"; grep -q "RESULT SAME OK" "$OUT/same_b.log" || bad=1
[ $(ls certificates/*.npz | wc -l) -eq 14 ] || { echo "14 certificates expected"; bad=1; }
for c in certificates/*.npz; do n=$(basename "$c" .npz)
  for p in b a; do $PY -B program_$p.py "$c" > "$OUT/$n.$p.log" 2>&1; tail -1 "$OUT/$n.$p.log"; tail -1 "$OUT/$n.$p.log" | grep -q "PASS" || bad=1; done; done
$PY -B controls.py $PY certificates/A_0.35-0.40_at_0.40.npz > "$OUT/controls.log" 2>&1; tail -1 "$OUT/controls.log"; grep -q "RESULT CONTROLS OK" "$OUT/controls.log" || bad=1
[ $bad = 0 ] && echo "RESULT ALL PASSED" || echo "RESULT FAILED"
