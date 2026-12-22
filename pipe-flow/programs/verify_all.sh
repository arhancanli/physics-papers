#!/bin/bash
# Re-runs the whole verification.   usage: ./verify_all.sh [number of parallel jobs, default 4]      (PYTHON=... chooses the interpreter)
# Parts, independent of each other: program 1 and program 2 on each strip, the controls, the eigenvalue comparison. One part alone:
#   python3 program1.py s07      python3 program2.py s07      python3 controls.py      python3 eigenvalues.py
# After all strips: assemble.py and cover2.py. The logs of the authors' run are in reference_logs/.
cd "$(dirname "$0")" || exit 1; PY=${PYTHON:-python3}; J=${1:-4}; mkdir -p logs; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
(cd .. && shasum -a 256 -c SHA256SUMS --quiet) && echo "checksums as published" || { echo "CHECKSUM MISMATCH"; exit 1; }
S=$(cd certificates && ls s*.npy | sed 's/.npy//' | sort -r)
{ for s in $S; do echo "program1.py $s"; done; for s in $S; do echo "program2.py $s"; done; echo controls.py; echo eigenvalues.py; } |
  xargs -P "$J" -L 1 sh -c 'f=logs/$(echo "$*" | tr " " "_").log; "$0" "$@" > "$f" 2>&1; grep RESULT "$f" || echo "FAILED: $*"' "$PY"
"$PY" assemble.py | tee logs/assemble.log; "$PY" cover2.py | tee logs/cover2.log
grep -q "^RESULT controls: all as expected" logs/controls.py.log && ! grep -q "[1-9][0-9]* refused" logs/program*.log && echo "RESULT verify_all: finished, no refusal, controls as expected"
