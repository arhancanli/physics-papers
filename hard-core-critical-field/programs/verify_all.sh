#!/bin/sh
# Runs the pieces listed in pieces.txt, writes OUT/NAME.log and OUT/NAME.exit, and lets judge.py decide.
# usage: sh verify_all.sh [python] [number of processes at a time, default 1] [folder OUT for the output, default out]
# A piece that has finished is not run again; delete OUT to start from the beginning.  PYFLAGS may hold options for python.
# The last line is ALL VERIFIED, with exit status 0, only if every piece has finished, every test passes and every control is refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; JOBS="${2:-1}"; OUT="${3:-out}"
if ! "$PY" $PYFLAGS -c 'import sys, numpy, scipy, mpmath, flint; print("python", sys.version.split()[0])'; then
  echo "python with numpy, scipy, mpmath and python-flint is needed (requirements.txt)"; echo "FAILED"; exit 1; fi
export PY PYFLAGS OUT PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p "$OUT" || { echo "FAILED"; exit 1; }
while read -r n rest; do [ -e "$OUT/$n.exit" ] || echo "$n $rest"; done < pieces.txt | \
  xargs -P "$JOBS" -L 1 sh -c 'f=$1; shift; "$PY" $PYFLAGS "./$f.py" "$@" > "$OUT/$0.log" 2>&1; r=$?; [ $r -ge 128 ] || echo $r > "$OUT/$0.exit"'
bad=0; done=0; all=0
while read -r n rest; do
  all=$((all+1)); if [ ! -e "$OUT/$n.exit" ]; then echo "$n: NOT FINISHED"; bad=1; continue; fi
  done=$((done+1)); m=$("$PY" $PYFLAGS ./judge.py "$n" "$OUT/$n.log" "$(cat "$OUT/$n.exit")") || bad=1; echo "$n: $m"
done < pieces.txt
echo "finished: $done of $all pieces"
if [ "$bad" = 0 ] && [ "$done" -gt 0 ] && [ "$done" = "$all" ]; then echo "ALL VERIFIED"; exit 0; fi
echo "FAILED OR INCOMPLETE"; exit 1
