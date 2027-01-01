#!/bin/bash
# Runs all programs (python3 with numpy, below 200 MB, a few minutes at most) and compares the file list. Usage: bash verify.sh [PYTHON]
set -eu; cd "$(dirname "$0")"; P=${1:-python3}
shasum -a 256 -c SHA256SUMS | grep -v ': OK$' || echo "file sums agree"
"$P" -B programs/contour.py | grep "ALL CHECKS PASSED"; "$P" -B programs/check.py | grep "BOTH PROGRAMS AGREE"; "$P" -B programs/model.py | grep "MODEL TEST PASSED"; "$P" -B programs/grid.py | grep "^Nd-LSCO"
