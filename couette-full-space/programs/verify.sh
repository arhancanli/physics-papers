#!/bin/sh
# sh programs/verify.sh PYTHON STAGE OUTPUT_FOLDER      run in the main folder of the release; ends with ALL VERIFIED (stage) or with FAILED and exit code 1
# quick : checksums; tests of the algebra; program 2: everything except the large matrices; program 1: residuals, existence, counts in SSS and AAS (about 3 minutes, 0.3 GB)
#         the verdicts of the large matrices (and the strain bound of program 1) are only READ from logs/
# one   : checksums, program 1 complete in all four classes: a complete proof (about an hour, 0.8 GB)
# two   : checksums, program 2 complete; the witness S is made by program 1 first if it is not in OUTPUT_FOLDER (another hour, 0.8 GB)
# full  : quick, one, two, the controls that must be refused, the further check program, the floating-point spectra (three to five hours, 0.8 GB)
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
part() { for p in "$@"; do echo "-- $p"; "$PY" -B $P/run.py $p || stop "$p"; if [ -f logs/$p.log ]; then "$PY" -B $P/compare.py logs "$OUT" $p || stop "$p: different from logs/$p.log"; else echo "$p: no stored log, not compared"; fi; done; }
stored() { for p in "$@"; do grep -q "^PART $p OK" logs/$p.log || stop "stored log of $p"; echo "read $p from logs/ (NOT computed): $(grep '^RESULT.*C1' logs/$p.log | tail -1 | cut -c1-120)"; done; }
quick() { part ALGEBRA Q1 DATA2; }
one() { part DATA1 MAKE_SSS MAKE_AAS MAKE_ASA MAKE_SAA; }
two() { part DATA2; for c in SSS AAS ASA SAA; do [ -f "$OUT/S_$c.npy" ] && [ -f "$OUT/cfg_$c.json" ] || part MAKE_$c; part OP2_$c; done; }
case $STAGE in
  quick) sums; quick; grep -q '^RESULT strain OK' logs/DATA1.log || stop 'stored strain bound of program 1'; stored MAKE_SSS MAKE_AAS MAKE_ASA MAKE_SAA OP2_SSS OP2_AAS OP2_ASA OP2_SAA;;
  one) sums; one;;
  two) sums; two;;
  full) sums; quick; one; two; part T0_SSS T0_ASA T0_SAA SGN_AAS KAP_AAS CHECKRES CHECK_AAS CHECK_ASA CHECKT0_ASA SPEC_SSS SPEC_AAS SPEC_ASA SPEC_SAA;;
  *) part "$STAGE";;
esac
echo "ALL VERIFIED ($STAGE)"
