#!/bin/bash
# Runs all checks, one after the other (a few minutes, below 280 MB). PY or PYTHON = python with numpy and scipy.
cd "$(dirname "$0")" || exit 1; PY=${PY:-${PYTHON:-python3}}; OUT=$(mktemp -d "${TMPDIR:-/tmp}/anyons.XXXXXX"); bad=0
run(){ "$PY" -I -B "$@" > "$OUT/log" 2>&1 || { echo "FAIL $1 (program stopped)"; tail -3 "$OUT/log"; bad=1; return 1; }; }
want(){ n=$(grep -cE -- "$2" "$OUT/log"); if [ "$n" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: $n lines, expected $3"; bad=1; fi; }
run hops_enumeration.py 6 && { want "signs by enumeration: s, v bosons" '^(s|v) kappa = s1/s2: \[1\]' 2; want "signs by enumeration: sv fermion" '^sv kappa = s1/s2: \[-1\]' 1; want "control: hop without vison refused" 'refused in 6 of 6' 1; }
run triangle.py && want "signs by linear algebra, three places" "'s': \(1, 1\), 'v': \(1, 1\), 'sv': \(-1, 1\)" 3
run two_sheets.py && { want "glued surface, toric code: equal" 'EQUAL$' 3; want "glued surface, toric code: controls differ" 'DIFFERENT$' 5; }
run surfaces.py && { want "surfaces from tiles: equal" '-> EQUAL' 3; want "surfaces from tiles: four points, Euler number -2" 'meet 4, V-E\+F = -2' 2; }
run duality_toric.py && { want "duality: as expected" 'expected .* ok' 12; want "duality: other than expected" 'OTHER THAN' 0; }
rm -r "$OUT"; [ $bad = 0 ] && echo "all checks passed" || { echo "some checks failed"; exit 1; }
