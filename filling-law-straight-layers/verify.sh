#!/bin/bash
# Checks the file list and runs the programs (Python 3 with numpy and scipy, a few minutes). Usage: bash verify.sh
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); bad=0
for p in bound fd2d cellnumbers salttime "tubes 1 2 3 4 6 8"; do
  set -- $p; n=$1; shift
  "${PYTHON:-python3}" -B programs/$n.py "$@" > "$T/$n.log" 2>/dev/null || bad=1
  if diff programs/$n.log "$T/$n.log" > /dev/null; then echo "$n: same output"; else echo "$n: output differs (last digits may depend on the machine)"; bad=1; fi
done
exit $bad
