#!/bin/sh
# sh programs/verify.sh [PYTHON] [STAGE] [JOBS] [OUTPUT_FOLDER]      in the main folder; stages: logs, quick, "cell NN", six, controls, full (see run.py)
# last line: ALL RUNS PASSED (stage), or FAILED and exit code 1. This runs the programs; it does not verify the proofs.
PY=${1:-python3}; STAGE=${2:-quick}; JOBS=${3:-1}; OUT=${4:-verify-out}
stop() { echo "FAILED: $*"; exit 1; }
[ -f programs/run.py ] || stop "start this script in the main folder"
"$PY" -c 'import sys, numpy, scipy, flint; assert sys.version_info >= (3, 9)' 2>/dev/null || stop "Python 3.9 or later with numpy, scipy and python-flint is needed (programs/requirements.txt)"
"$PY" -B - <<'END' || stop "checksums"
import hashlib
for line in open('SHA256SUMS'):
    h, name = line.split(None, 1)
    assert hashlib.sha256(open(name.strip(), 'rb').read()).hexdigest() == h, name
print('ok   checksums')
END
exec "$PY" -B programs/run.py $STAGE "$JOBS" "$OUT"
