#!/bin/bash
# Checks the file list and runs all four programs again (half a minute to two minutes). Every program holds controls that must fail and ends with an error if a test is missed.
# Needs Python 3 with numpy and scipy. Usage: PYTHON=python3 bash verify.sh
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); P="${PYTHON:-python3}"; bad=0
for x in closed_forms axisym rods_sources rods_mesh; do
  "$P" -B programs/$x.py > "$T/$x" || { echo "FAILED: $x"; grep FAILED "$T/$x"; bad=1; }
  n=0; while read -r line; do grep -qF -- "$line" "logs/$x.log" || { n=$((n+1)); echo "differs from the log (last digits may depend on the machine): $line"; }; done < <(grep -v "^peak" "$T/$x")
  echo "$x: $(grep -cv '^peak' "$T/$x") lines, $n differ from the log"
done
[ $bad = 0 ] && echo "ALL CHECKS PASSED"; exit $bad
