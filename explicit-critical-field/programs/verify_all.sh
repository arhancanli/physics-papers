#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [logs|quick]
#   without a second argument: builds the two C programs, runs everything (about 40 minutes, one thread, each program below 250 MB), compares with the paper
#   quick: the same without the Python certificate, which is slow (about 12 minutes)
#   logs:  only compares the reference logs in logs/ with the paper (a second)
# New logs go to a new temporary folder, or to $OUT. CC chooses the C compiler. A missing interpreter or compiler, a crashed program, a failed test, a control
# that is not refused, or a number that differs from the paper ends with FAILED and a non-zero status. ALL VERIFIED appears only if everything agrees.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"; CC="${CC:-cc}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -I -B -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
case "${2:-}" in ''|logs|quick) ;; *) fail "unknown argument '$2'";; esac
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"; MODE=reference
if [ "${2:-}" != logs ]; then
  "$PY" -I -B -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9) and int(numpy.__version__.split(".")[0]) >= 2' 2>/dev/null || fail "Python 3.9 or later with numpy 2 and scipy is needed (requirements.txt)"
  command -v "$CC" >/dev/null 2>&1 || fail "no C compiler '$CC'"
  MODE=new; [ "${2:-}" = quick ] && MODE=quick
  LOGS="${OUT:-}"
  if [ -z "$LOGS" ]; then LOGS=$(mktemp -d "${TMPDIR:-/tmp}/explicit.XXXXXX") || fail "no temporary folder"; else mkdir -p "$LOGS" || fail "cannot write $LOGS"; fi
  BIN=$(mktemp -d "${TMPDIR:-/tmp}/explicitbin.XXXXXX") || fail "no temporary folder"
  for p in cert_interval cert_c; do "$CC" -O2 -ffp-contract=off -o "$BIN/$p" "$DIR/$p.c" -lm > "$LOGS/build_$p.log" 2>&1 || fail "compiling $p.c"; done
  run() { n=$1; shift; "$@" > "$LOGS/$n.log" 2>&1 || { tail -5 "$LOGS/$n.log" >&2; fail "$n"; }; echo "$n: $(tail -1 "$LOGS/$n.log" | cut -c1-150)"; }
  for t in constants formulas tests_one tests_two trial murange checks; do run $t "$PY" -I -B "$DIR/$t.py"; done
  for r in half quarter wide; do
    run text_$r "$PY" -I -B "$DIR/to_text.py" $r
    run interval_$r "$BIN/cert_interval" "$DIR/designs_$r.txt" 0 999
    run c_$r "$BIN/cert_c" "$DIR/designs_$r.txt"
    run interval_${r}_field "$BIN/cert_interval" "$DIR/designs_$r.txt" 0 999 100
    run interval_${r}_eta "$BIN/cert_interval" "$DIR/designs_$r.txt" 0 999 1 0.006
    run c_${r}_field "$BIN/cert_c" "$DIR/designs_$r.txt" 100
    run c_${r}_eta "$BIN/cert_c" "$DIR/designs_$r.txt" 1 0.006
  done
  run interval_half_field126 "$BIN/cert_interval" "$DIR/designs_half.txt" 0 999 1.6
  if [ "$MODE" = new ]; then
    for r in half quarter wide; do run python_$r "$PY" -I -B "$DIR/cert_python.py" $r; done
    for z in field product domination; do run python_half_$z "$PY" -I -B "$DIR/cert_python.py" half $z; done
  fi
  rm -f "$BIN/cert_interval" "$BIN/cert_c"; rmdir "$BIN"
  echo "logs: $LOGS"
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" $MODE || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL VERIFIED"
