#!/bin/bash
# Controls that must be refused, each for the right reason.  usage: controls.sh PYTHON FLOW1BINARY small|big     (big: 25 sites)
PY="$1"; P1="$2"; bad=0
expect(){ if printf '%s' "$2" | grep -qE "$3"; then echo "ok   $1"; else echo "FAIL $1"; bad=1; fi; printf '       %s\n' "$(printf '%s' "$2" | sed 's/time [0-9]*s//' | head -1 | cut -c1-200)"; }
one(){ "$PY" -I -B clusters.py "$1" | SHIFTS="$2" "$P1" $3 | "$PY" -I -B bounds.py; }
two(){ "$PY" -I -B flow2.py "$@"; }
if [ "$3" = small ]; then
expect "program 1, one bond left out of the matrix: geometry test"            "$(one square21:4 2246000 3)" 'NOT CERTIFIED: geometry, 2 x 31 bonds'
expect "program 2, one bond left out of the matrix: geometry test"            "$(two square21:4:2.246 --drop)" 'NOT CERTIFIED: geometry, 2 x 31 bonds'
expect "program 1, one entry of the trial vector altered: enclosure too wide" "$(one square21:4 2246000 1)" 'NOT CERTIFIED: (energy enclosure too wide|residual too large)'
expect "program 1, one weight made negative: weight not positive"             "$(one square21:4 2246000 2)" 'NOT CERTIFIED: weight or trial vector not positive'
expect "program 2, one weight made negative: no positive vector"              "$(two square21:4:2.246 --spoil)" 'NOT CERTIFIED: no positive vector'
expect "program 1, 21 sites, h/J = 0.25, weight a = 2.3 too large: flow above 1"  "$(one square21:4 2300000)" 'flowcut<= 1\.036120.* NOT BELOW 1'
expect "program 2, the same"                                                  "$(two square21:4:2.3)" 'flowcut<= 1\.036120.* NOT BELOW 1'
expect "program 1, weight a = 5 above the odd level: not certified"           "$(one square21:4 5000000)" 'NOT CERTIFIED: odd weight not positive'
expect "program 2, the same"                                                  "$(two square21:4:5)" 'NOT CERTIFIED: the shift a is not below'
expect "21 sites are not enough for h/J = 1/3.249: flow above 1"              "$(one square21:3.249 0)" 'flowcut<= 1\.0[0-9]* NOT BELOW 1'
else
expect "program 1, 25 sites, h/J = 0.32, a = 0: flow above 1"                 "$(one square25:25/8 0)" 'flowcut<= 1\.[0-9]* NOT BELOW 1'
expect "program 2, the same"                                                  "$(two square25:25/8:0)" 'flowcut<= 1\.[0-9]* NOT BELOW 1'
fi
[ $bad = 0 ] && echo "CONTROLS ($3): ALL REFUSED AS EXPECTED" || { echo "CONTROLS ($3): FAILURE"; exit 1; }
