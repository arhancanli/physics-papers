#!/bin/sh
# usage: sh verify.sh [PYTHON] [limits]     every check of the paper, controls included; about one minute, up to 250 MB.  With "limits" also the clusters of Section 8.
# This tests the formulas and the numbers.  It does not verify the proofs.
PY=${1:-python3}; cd "$(dirname "$0")" || exit 1; bad=0
run() { echo "== $*"; "$PY" -I -B "$@" || { echo "FAILED: $*"; bad=1; }; }
run identities.py; run check_rules.py; run binding.py; run sharp.py 1; run uniform.py
if [ "$2" = limits ]; then run limits.py ring 1 V; run limits.py layer 1; fi
if [ $bad = 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOMETHING FAILED"; exit 1; fi
