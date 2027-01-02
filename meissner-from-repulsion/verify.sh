#!/bin/sh
# Runs the programs one after the other (Python 3 with numpy, scipy and python-flint, about six minutes, below 280 MB).
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
go() { # LOGNAME "text that must occur" program arguments
 l="logs/$1.log"; want="$2"; shift 2
 $RUN "$P" -B "$@" > "$l" 2>&1; r=$?
 if [ $r -eq 0 ] && grep -qE "$want" "$l" && ! grep -qE "Traceback|STOP|BAD" "$l"; then echo "PASS $l"; else echo "FAIL $l"; bad=1; fi
}
go cert_cell "certified Delta <= 0\.88" cert_cell.py .
go cell2 "proved Delta <= 0\.831" cell2.py cell
go cell2_ring "J_0 = 100\.48469" cell2.py ring
go cell2_control "CONTROL 2 1/20 refused" cell2.py control
go cert_ring_pair "Delta_ring <= 1\.4858" cert_ring.py pair
go cert_ring_flux "g_\*\^2 >= 0\.17165" cert_ring.py flux 2
go ring2 "^PROVED: g_\*\^2 >= 0\.1716" ring2.py
go ring2_control "^NOT PROVED|not proved" ring2.py "1/(2*.1718)" control
go price2_a "violated 0 of 6" price2.py a
go price2_b "extrapolated J_0 100\." price2.py b
go price2_c "must be 0 by the mirror" price2.py c
go mirror2 "above 1: 0 of" mirror2.py 7 24
go lemmaU "CONTROL" lemmaU.py .
go tests "violated 0 of 6" tests.py . a
go uniform_flux "one before: yes" uniform_flux.py
go spins_price "operator inequality: violated 0 of" spins_price.py
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
