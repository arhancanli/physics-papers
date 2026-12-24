#!/bin/sh
# sh programs/verify.sh PYTHON STAGE OUTPUT_FOLDER      run in the main folder of the release; ends with ALL VERIFIED (stage) or with FAILED and exit code 1
# quick : checksums, everything except the large matrices, both programs (about 5 minutes, 0.4 GB); the verdicts of the large matrices are only READ from logs/
# one   : quick, and the large matrices of program 1: a complete proof by program 1 (about 15 minutes, 0.7 GB)
# two   : quick, and the large matrices of program 2: a complete proof by program 2 (about 30 minutes, 0.5 GB)
# full  : one, two, all controls that must be refused, all tests, the further check program (one to three hours, 0.8 GB)
# any other word: the part of that name of run.py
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
part() { for p in "$@"; do echo "-- $p"; "$PY" -B $P/run.py $p || stop "$p"; [ $p = make ] || "$PY" -B $P/compare.py logs "$OUT" $p || stop "$p: different from logs/$p.log"; done; }
stored() { for p in "$@"; do grep -q "^PART $p OK" logs/$p.log || stop "stored log of $p"; echo "read $p from logs/ (NOT computed): $(grep '^RESULT.*OK' logs/$p.log | tail -1 | cut -c1-110)"; done; }
quick() { part algebra E1rest E2rest S1rest S2rest; }
case $STAGE in
  quick) sums; quick; stored E1op E2op S1op S2op;;
  one) sums; quick; part E1op S1op;;
  two) sums; quick; part E2op S2op;;
  full) sums; quick; part E1op S1op E2op S2op E1wide E1theta0 E1weak E2theta0 S1theta0 S1sign S1kappa S2theta0 S2kappa cross direct make checkE checkS checkStheta0 classes;;
  *) part "$STAGE";;
esac
echo "ALL VERIFIED ($STAGE)"
