#!/bin/bash
# Re-runs the whole verification.   usage: ./verify_all.sh [number of parallel jobs, default 4] [all | strips | long]      (PYTHON=... chooses the interpreter)
#   strips: Theorem 1 (0 < Re <= 3000, as in version 1)      long: Theorem 3 (long waves at every Re, new in version 2)
# Parts, independent of each other: program 1 and program 2 on each strip or list, the controls, the tests. One part alone, for example
#   python3 program1.py s07      python3 program2.py s07      python3 controls.py      python3 eigenvalues.py
#   python3 long1.py l03         python3 long2.py l03         python3 long_controls.py python3 long_tests.py
# A part that was stopped from outside (for example for lack of memory) is listed as FAILED; run it alone, then the assembly programs again.
# After all parts: assemble.py, cover2.py, long_assemble.py, long_cover2.py. The logs of the author's run are in reference_logs/.
cd "$(dirname "$0")" || exit 1; PY=${PYTHON:-python3}; J=${1:-4}; W=${2:-all}; mkdir -p logs; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
(cd .. && shasum -a 256 -c SHA256SUMS --quiet) && echo "checksums as published" || { echo "CHECKSUM MISMATCH"; exit 1; }
S=$(cd certificates && ls s*.npy | sed 's/.npy//' | sort -r); Q=$(cd certificates_long && ls l*.npy | sed 's/.npy//')
{ if [ "$W" != long ]; then for s in $S; do echo "program1.py $s"; done; for s in $S; do echo "program2.py $s"; done; echo controls.py; echo eigenvalues.py; fi
  if [ "$W" != strips ]; then for s in $Q; do echo "long1.py $s"; done; for s in $Q; do echo "long2.py $s"; done; echo long_controls.py; echo long_tests.py; fi; } |
  xargs -P "$J" -L 1 sh -c 'f=logs/$(echo "$*" | tr " " "_").log; "$0" "$@" > "$f" 2>&1; grep RESULT "$f" || echo "FAILED: $*"' "$PY"
if [ "$W" != long ]; then
  "$PY" assemble.py | tee logs/assemble.log; "$PY" cover2.py | tee logs/cover2.log
  grep -q "^RESULT controls: all as expected" logs/controls.py.log && ! grep -q "[1-9][0-9]* refused" logs/program*.log && grep -q "0 < Re <= 3000" logs/assemble.log && echo "RESULT verify_all, Theorem 1: finished, no refusal, controls as expected"
fi
if [ "$W" != strips ]; then
  "$PY" long_assemble.py | tee logs/long_assemble.log; "$PY" long_cover2.py | tee logs/long_cover2.log
  grep -q "^RESULT long-wave controls: all as expected" logs/long_controls.py.log && ! grep -q "[1-9][0-9]* refused" logs/long1*.log logs/long2*.log && grep -q "^RESULT long waves: covered" logs/long_assemble.log && grep -q "holes 0 " logs/long_cover2.log && echo "RESULT verify_all, Theorem 3: finished, no refusal, controls as expected"
fi
for f in logs/*.jsonl logs/*assemble.log logs/*cover2.log logs/long_controls.py.log logs/long_tests.py.log; do r=reference_logs/$(basename "$f"); [ -f "$f" ] && [ -f "$r" ] && { cmp -s "$f" "$r" || echo "note: $(basename "$f") differs from reference_logs/"; }; done
