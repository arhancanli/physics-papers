#!/bin/sh
# usage: sh programs/run_all.sh PYTHON OUTDIR [simulate]     (from the folder that contains the README)
set -u
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); LOGS="$HERE/../logs"; mkdir -p "$OUT" || exit 1; bad=0
if "$PY" -I -B "$HERE/check_lemmas.py" > "$OUT/check_lemmas.log" 2>&1 && grep -q "RESULT check_lemmas ALL OK" "$OUT/check_lemmas.log"; then tail -1 "$OUT/check_lemmas.log"; else echo "FAILED: check_lemmas"; bad=1; fi
if "$PY" -I -B "$HERE/tables.py" "$LOGS/frozen.log" "$LOGS/reacting.log" > "$OUT/tables.log" 2>&1 && cmp -s "$OUT/tables.log" "$LOGS/tables.log"; then echo "tables: the same numbers as in logs/tables.log"; else echo "FAILED: tables"; bad=1; fi
if [ "${3:-}" = simulate ]; then
  cc -O2 -o "$OUT/frozen" "$HERE/frozen.c" -lm && cc -O2 -o "$OUT/reacting" "$HERE/reacting.c" -lm || { echo "FAILED: compiler"; exit 1; }
  ( cd "$OUT" && : > frozen.log && : > reacting.log
    ./frozen 16 16 1 101 200 1000 1.0 1.1 1.2 1.3 1.4 1.5 1.6 2.0 >> frozen.log
    ./frozen 64 32 1 102 100 1000 1.0 1.05 1.1 1.15 1.2 1.25 1.3 1.4 1.5 2.0 >> frozen.log
    ./frozen 256 64 1 103 50 1000 1.0 1.05 1.1 1.15 1.2 1.25 1.5 2.0 >> frozen.log
    ./frozen 1024 128 1 104 12 800 1.0 1.03 1.06 1.09 1.12 1.5 2.0 >> frozen.log
    ./frozen 1024 128 1 105 12 800 1.0 1.03 1.06 1.09 1.12 1.5 2.0 >> frozen.log
    ./frozen 64 32 4 106 50 800 1.0 1.03 1.06 1.09 1.12 1.5 2.0 >> frozen.log
    ./reacting 16 16 1.36 201 20000 3.6 3.8 4.0 >> reacting.log
    ./reacting 64 32 1.36 202 8000 3.3 3.45 3.6 >> reacting.log
    ./reacting 256 64 1.36 203 1500 3.1 3.2 >> reacting.log
    ./reacting 256 64 1.36 204 1500 3.3 3.15 >> reacting.log
    ./reacting 1024 128 1.36 205 600 2.95 >> reacting.log
    ./reacting 1024 128 1.36 205 600 3.02 >> reacting.log
    ./reacting 1024 128 1.36 205 600 3.09 >> reacting.log
    ./reacting 1024 128 1.36 206 600 2.95 >> reacting.log
    ./reacting 1024 128 1.36 206 600 3.02 >> reacting.log
    ./reacting 1024 128 1.36 206 600 3.09 >> reacting.log
    ./reacting 1024 128 1.36 207 600 2.95 >> reacting.log
    ./reacting 1024 128 1.36 207 600 3.02 >> reacting.log
    ./reacting 1024 128 1.36 208 600 2.95 >> reacting.log
    ./reacting 1024 128 1.36 208 600 3.02 >> reacting.log
    ./reacting 1024 128 1.36 209 600 2.95 >> reacting.log
    ./reacting 1024 128 1.36 209 600 3.02 >> reacting.log
    ./reacting 1024 128 1.36 210 600 2.95 >> reacting.log
    ./reacting 1024 128 1.36 210 600 3.02 >> reacting.log
  )
  "$PY" -I -B "$HERE/tables.py" "$OUT/frozen.log" "$OUT/reacting.log" | tee "$OUT/tables_new.log"
fi
[ $bad = 0 ] && echo "ALL PROGRAMS GAVE THE EXPECTED RESULT" || { echo "PROBLEM"; exit 1; }
