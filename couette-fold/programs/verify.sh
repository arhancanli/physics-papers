#!/bin/sh
# sh programs/verify.sh PYTHON STAGE OUTPUT_FOLDER      run in the main folder of the release; ends with ALL VERIFIED (stage) or with FAILED and exit code 1
# quick : checksums, everything except the large matrices, both programs; the verdicts of the large matrices are only READ from logs/
# one   : quick, and the large matrices of program 1: a complete proof by program 1
# two   : quick, and the large matrices of program 2: a complete proof by program 2
# full  : one, two, all controls that must be refused, all tests, the further check program, the two branches
# any other word: the part of that name of run.py         (times and memory: README.md)
PY=${1:-python3}; STAGE=${2:-quick}; OUT=${3:-verify-out}; P=programs
stop() { echo "FAILED: $*"; exit 1; }
[ -f $P/run.py ] || stop "start this script in the main folder of the release"
"$PY" -c 'import sys; sys.exit(sys.version_info < (3, 9))' 2>/dev/null || stop "no Python 3.9 or newer: $PY"
"$PY" -c 'import numpy, scipy, mpmath, flint' 2>/dev/null || stop "Python packages missing, see $P/requirements.txt"
mkdir -p "$OUT" || stop "output folder"; OUT=$(cd "$OUT" && pwd); export OUT
sums() { "$PY" - <<'END' || stop "checksums"
import hashlib
for line in open('SHA256SUMS'):
    h, name = line.split(None, 1)
    assert hashlib.sha256(open(name.strip(), 'rb').read()).hexdigest() == h, name
print('ok   checksums')
END
}
part() { for p in "$@"; do echo "-- $p"; "$PY" -B $P/run.py $p || stop "$p"; if [ -f logs/$p.log ]; then "$PY" -B $P/compare.py logs "$OUT" $p || stop "$p: different from logs/$p.log"; else echo "no stored log of this part in logs/: verdict only"; fi; done; }
stored() { for p in "$@"; do f=logs/$p.log; [ -f $f ] || f=logs/earlier/$p.log; tail -1 $f | grep -q "^PART $p OK\|^RESULT part $p OK" || stop "stored log of $p"; echo "read $p from $f (NOT computed): $(grep '^RESULT.*operator OK' $f | tail -1 | cut -c1-110)"; done; }
quick() { part rest1 rest2 check_final check_tests; }
case $STAGE in
  quick) sums; quick; stored op1 op2;;
  one) sums; quick; part op1;;
  two) sums; quick; part op2;;
  full) sums; quick; part op1 op2 cross noborder1 noborder2 wrongq2 shift1 rough2 check_data check_strain check_op check_op420 check_noborder check_wrongq check_fold branches;;
  *) part "$STAGE";;
esac
echo "ALL VERIFIED ($STAGE)"
