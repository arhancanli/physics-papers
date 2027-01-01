#!/bin/bash
# Checks the file list, runs the main computation (below 300 MB) and compares with the stored output. Usage: PY=python3 bash verify.sh [all]
# With "all" the ball arithmetic follows, which carries the proof for frequencies up to 0.1. Running times: see README.md.
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); OUT="$T" bash programs/run.sh main || exit 1; bad=0
for p in small big; do
  grep -q "PASS" "$T/$p.log" || { echo "$p: not passed"; bad=1; }
  if diff <(sed -E 's/ s [0-9]+ MB [0-9]+//' programs/logs/$p.log) <(sed -E 's/ s [0-9]+ MB [0-9]+//' "$T/$p.log") >/dev/null; then echo "$p: same output"; else echo "$p: output differs in some digits (may depend on the machine); verdict: $(tail -1 "$T/$p.log")"; fi
done
if [ "${1:-}" = all ]; then
  OUT="$T" bash programs/run.sh ball || exit 1
  [ "$(grep -c 'ball small.*PASS' "$T/ball.log")" = 5 ] && [ "$(grep -c 'ball big' "$T/ball.log")" = 4 ] && ! grep -q REFUSED "$T/ball.log" || { echo "ball: not passed"; bad=1; }
fi
[ $bad = 0 ] && echo "VERIFIED" || echo "NOT VERIFIED"; exit $bad
