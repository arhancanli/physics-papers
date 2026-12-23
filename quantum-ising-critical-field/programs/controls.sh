#!/bin/bash
# Controls that must be refused, each for the right reason.  usage: controls.sh PYTHON PROG1BINARY
PY="$1"; P1="$2"; bad=0
expect(){ if printf '%s' "$2" | grep -qE "$3"; then echo "ok   $1"; else echo "FAIL $1"; printf '%s\n' "$2" | head -3; bad=1; fi; }
one(){ "$PY" -I -B clusters.py "$1" | "$P1" $2 | "$PY" -I -B bounds1.py; }
expect "program 1, one entry of the trial vector altered: enclosure too wide"   "$(one square16:3.3:f 1)" 'NOT CERTIFIED: (energy enclosure too wide|residual too large)'
expect "program 1, one weight made negative: weight not positive"               "$(one square16:3.3:f 2)" 'NOT CERTIFIED: weight or trial vector not positive'
expect "program 1, one bond left out of the matrix: flow differs from 1.123951" "$(one square9:3.249:f 3 | grep -v 'flowcut<= 1.123951')" 'flowcut<= [0-9]'
expect "program 2, one weight made negative: no positive vector"                "$("$PY" -I -B prog2.py square16:3.3:f --spoil)" 'NOT CERTIFIED: no positive vector'
expect "integral, a constant 0.45530 below the true value: not proved"          "$(sed 's/fmpq(45536,100000)/fmpq(45530,100000)/' integrals1.py | "$PY" -I -B -)" 'I_3 < 4553/10000: NOT PROVED'
L="$(one square25:2.80)"; printf '%s\n' "$L" > "${TMPDIR:-/tmp}/ctl.$$"
expect "5 x 5 cluster, g = 2.80: the order inequality does not hold"            "$("$PY" -I -B -c "
import re,sys; from fractions import Fraction as Q
t=open(sys.argv[1]).read(); x=Q(re.search(r'X<= (\S+)',t)[1]); p,q=map(Q,re.findall(r'G>= (\S+)',t)); print('refused' if (1+2*p+q)**2<=Q('2.80')*x*Q('1.0757')**2 else 'accepted')" "${TMPDIR:-/tmp}/ctl.$$")" 'refused'; rm -f "${TMPDIR:-/tmp}/ctl.$$"
expect "5 x 5 cluster, g = 3.247: flow with cut above 1"                        "$(one square25:3.247:f)" 'flowcut<= 1\.0019'
expect "octahedron with 25 sites, g = 5.39: flow with cut above 1"              "$(one ball25:5.39:f)" 'flowcut<= 1\.0073'
F="${TMPDIR:-/tmp}/ctl2.$$"; sed 's/^\(route 2: I_3 .*\): PROVED/\1: NOT PROVED/' ../logs/integrals.log > "$F"
expect "last step, one integral marked as not proved: theorem not proved"      "$("$PY" -I -B final.py "$F" ../logs/program1.log ../logs/program2[abcd].log)" 'THEOREM.*: NOT PROVED'; rm -f "$F"
[ $bad = 0 ] && echo "CONTROLS: ALL REFUSED AS EXPECTED" || { echo "CONTROLS: FAILURE"; exit 1; }
