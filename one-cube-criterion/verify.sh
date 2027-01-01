#!/bin/sh
# Runs the four programs (Python 3 with numpy and scipy), about a minute; writes nothing. PYTHON=... selects the interpreter.
cd "$(dirname "$0")/programs" || exit 1; P=${PYTHON:-python3}; bad=0
for f in tests_dense toy_certificate window tests_sparse; do echo "== $f"; "$P" -B $f.py || bad=1; done
[ $bad = 0 ] && echo "ALL PASSED" || { echo "FAILED"; exit 1; }
