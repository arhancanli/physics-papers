#!/bin/bash
# Checks the file list, builds and runs all programs (Python 3 with numpy, a C++17 compiler, about ten minutes, below 300 MB). Usage: bash verify.sh
cd "$(dirname "$0")" || exit 1
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS || exit 1; else shasum -a 256 -c SHA256SUMS || exit 1; fi
T=$(mktemp -d); bad=0
"${PYTHON:-python3}" -B programs/one_site.py > "$T/one_site.log" || bad=1
for p in structure structure2 window24; do
  "${CXX:-c++}" -O2 -std=c++17 -o "$T/$p" "programs/$p.cpp" && "$T/$p" > "$T/$p.log" || bad=1
done
for p in one_site structure structure2 window24; do
  if diff <(grep -v '^peak' programs/$p.log) <(grep -v '^peak' "$T/$p.log"); then echo "$p: same output"; else echo "$p: output differs (last digits and residuals may depend on the machine)"; bad=1; fi
done
exit $bad
