#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.   Every part is independent, single-threaded and small.
#   quick (about 5 minutes together):  algebra  theorem  controls  float  main2  radius2
#   longer: cores3 (3 to 5 min)  figure (half a minute)  rest2 (10 min)  main1-bare  main1-1  main1-1.5  main1-2 (about 5 to 10 min each)  radius1 (15 min)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- algebra theorem controls float cores3 figure main2 radius2 rest2 main1-bare main1-1 main1-1.5 main1-2 radius1
OUT="${OUT:-${TMPDIR:-/tmp}/static-star-$$}"; mkdir -p "$OUT" || exit 1; BAD=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
note() { echo "$1: $2"; [ "$2" = PASS ] || BAD=1; }
py() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2>&1; tail -1 "$OUT/$n.log"; tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK' || BAD=1; }
chk() { p="$1"; shift; if "$PY" -I -B check_results.py "$OUT" "$@" > "$OUT/check_$p.txt"; then note "$p" PASS; else grep WRONG "$OUT/check_$p.txt"; note "$p" FAIL; fi; }
one() { sh run_prog1.sh "$PY" "$OUT" "$@" || BAD=1; }
for part in "$@"; do case $part in
  algebra)    py algebra check_algebra.py;;
  theorem)    py theorem check_theorem.py balls;;
  controls)   py crossed check_theorem.py crossed; py surface check_theorem.py surface     # crossed equations of state; condition (S) violated
              sh run_prog2.sh "$OUT" control; one "bare caps 3"; chk controls control;;      # dp/d eps <= 1/3: the value of C must be refused
  float)      py prog3_table prog3_float.py table; chk float prog3;;
  cores3)     py prog3_cores prog3_float.py cores; chk cores3 cores3;;                   # Table 2 with program 3
  figure)     py prog3_figure prog3_float.py figure; py figure check_figure.py "$OUT/prog3_figure.log"; chk figure figure;;
  main2)      sh run_prog2.sh "$OUT" bare density1 density15 density2; chk main2 bare:1 1:1 1.5:1 2:1;;
  radius2)    sh run_prog2.sh "$OUT" radius hand; chk radius2 radius hand:1;;
  rest2)      sh run_prog2.sh "$OUT" cores1 cores2 radiuscores; chk rest2 cores radiuscores;;
  main1-bare) one "bare caps" "bare right" "bare left"; chk "$part" bare:1;;
  main1-1|main1-1.5|main1-2) f=${part#main1-}; one "$f hand" "$f caps" "$f right" "$f left"; chk "$part" "$f:1";;
  radius1)    one "1 radius:1.4" "1 radius:2.0" "1.5 radius:1.4" "1.5 radius:2.0" "2 radius:1.4" "2 radius:2.0"; chk radius1 radius;;
  reference)  if "$PY" -I -B check_results.py ../logs bare 1 1.5 2 radius cores radiuscores hand control prog3 cores3 figure > "$OUT/reference.txt"; then note reference PASS; else grep WRONG "$OUT/reference.txt"; note reference FAIL; fi;;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
