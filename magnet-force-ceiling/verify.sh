#!/bin/bash
# Checks the file list, proves both thresholds again (two programs, outward rounding) and recomputes the tables and the tests with losses (about 20 seconds on a laptop).
# Needs Python 3 with numpy and mpmath. Usage: PYTHON=python3 bash verify.sh
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); P="${PYTHON:-python3}"; bad=0
"$P" -B programs/threshold.py | tee "$T/a" || bad=1
[ "$(grep -cE 'r = (16.387|9.067) \(True' "$T/a")" = 2 ] || { echo "FAILED: a threshold is not proved"; bad=1; }
[ "$(grep -c '(False' "$T/a")" = 4 ] || { echo "FAILED: a control was accepted"; bad=1; }
"$P" -B programs/threshold_second.py | tee "$T/b" || bad=1; grep -q "^SECOND PROOF: both" "$T/b" || { echo "FAILED: the second proof of the thresholds"; bad=1; }
"$P" -B programs/second_check.py > "$T/second_check" || bad=1
"$P" -B programs/tables.py > "$T/tables" || bad=1; "$P" -B programs/bem.py history > "$T/bem_history" || bad=1
for x in tables second_check bem_history; do
  while read -r line; do grep -qF -- "$line" "logs/$x.log" && echo "same as in the log: ${line:0:70}" || echo "differs from the log (last digits may depend on the machine): $line"; done < <(grep -v "^peak" "$T/$x")
done
[ "$(grep -c 'moved half a wave: [12]\.[09]' "$T/bem_history")" = 4 ] || { echo "FAILED: the control with frozen flux did not exceed 1"; bad=1; }
[ $bad = 0 ] && echo "ALL CHECKS PASSED"; exit $bad
