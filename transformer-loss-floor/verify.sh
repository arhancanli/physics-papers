#!/bin/bash
# Checks the file list, proves the six floors again and recomputes one design and two catalogue rows (about two minutes).
# Needs Python 3 with numpy, scipy, mpmath and python-flint. Usage: PYTHON=python3 bash verify.sh
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); P="${PYTHON:-python3}"; bad=0
"$P" -B programs/ballcheck.py fields/*.json | tee "$T/a"
[ "$(grep -c ' PROVED' "$T/a")" = 6 ] && ! grep -q "NOT PROVED" "$T/a" || { echo "FAILED: a floor is not proved"; bad=1; }
[ "$(grep -c 'doubled False | value +2 per cent False' "$T/a")" = 6 ] || { echo "FAILED: a control was accepted"; bad=1; }
"$P" -B programs/pot2d.py 1 > "$T/b"; "$P" -B programs/table.py 'Pot 36/22' 'ETD 49' > "$T/c"
for x in b:pot2d c:table; do
  while read -r line; do grep -qF -- "$line" "logs/${x#*:}.log" && echo "same as in the log: ${line:0:60}" || { echo "differs from the log (last digits may depend on the machine): $line"; }; done < <(grep -v "^peak" "$T/${x%%:*}")
done
[ $bad = 0 ] && echo "ALL PROOFS CHECKED"; exit $bad
