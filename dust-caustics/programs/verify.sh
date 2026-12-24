#!/bin/sh
# usage: sh programs/verify.sh [python] [logs|full]
#   "logs":  compares the reference logs in programs/logs with the numbers and curves of the paper (a second)
#   default: also repeats the floating-point runs, the upper end of the certificate with a shorter series (P=90), and two controls that must fail (about 4 minutes, below 150 MB)
#   "full":  also repeats both programs of the certificate as in the paper, with both ends of the interval (about 12 minutes more; the reference logs come from separate runs, this mode was not run in one piece)
# Any failed run, a control that does not fail, or a number that differs ends with FAILED and a non-zero status. This does not verify the proofs.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"; MODE="${2:-short}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -c 'import sys, numpy, flint; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and python-flint is needed"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2
"$PY" -I -B "$DIR/check_paper.py" || fail "a reference log does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
if [ "$MODE" != logs ]; then
  NEW=$(mktemp -d) || fail "no temporary folder"
  run() { n=$1; shift; echo "running $n"; "$PY" -I -B "$@" > "$NEW/$n.log" 2> "$NEW/$n.err"; }
  run numbers_main "$DIR/numbers.py" main || fail numbers_main
  run numbers_linB "$DIR/numbers.py" linB || fail numbers_linB
  run short_upper "$DIR/program_one.py" 3 0.1 30 30 90 1.0492 || fail "upper end, P=90"
  tail -1 "$NEW/short_upper.log" | grep -q '^RESULT program_one .*PASS' || fail "upper end, P=90"
  run control_upper "$DIR/program_one.py" 3 0.1 30 30 90 1.0490 && fail "control: the wrong upper end 1.0490 was accepted"
  tail -1 "$NEW/control_upper.log" | grep -q "^RESULT .*FAIL ('no caustic at r1'" || fail "control_upper failed for another reason"
  run control_lower "$DIR/program_one.py" 3 0.1 30 30 90 1.0495 1.0492 && fail "control: the wrong lower end 1.0492 was accepted"
  tail -1 "$NEW/control_lower.log" | grep -q '^RESULT .*FAIL j0' || fail "control_lower failed for another reason"
  if [ "$MODE" = full ]; then
    run program_one "$DIR/program_one.py" 3 0.1 30 30 125 1.0492 1.0490 || fail program_one
    run program_two "$DIR/program_two.py" 3 0.1 30 30 130 1.0492 1.0490 720 || fail program_two
  fi
  "$PY" -I -B "$DIR/check_paper.py" compare "$NEW" || fail "a new log differs from the reference log"
  echo "new logs: $NEW"
fi
echo "ALL RUNS AND COMPARISONS PASSED ($MODE)"
