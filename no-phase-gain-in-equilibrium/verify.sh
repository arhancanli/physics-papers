#!/bin/bash
# Checks the file list and runs both programs (Python 3 with numpy and mpmath, about ten seconds, below 100 MB). Usage: bash verify.sh
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); bad=0
for p in gibbs_check zeros_and_table; do
  "${PYTHON:-python3}" -B programs/$p.py > "$T/$p.log" || bad=1
  if diff <(grep -v '^peak' programs/$p.log) <(grep -v '^peak' "$T/$p.log"); then echo "$p: same output"; else echo "$p: output differs (last digits may depend on the machine)"; bad=1; fi
done
exit $bad
