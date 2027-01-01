#!/bin/bash
# ./verify.sh : chain_b completely, chain_a on the interval of U at the upper end of every row, small lattices, chain_c, ring of four. ./verify.sh --full : everything.
# PYTHON must have mpmath, numpy, scipy and python-flint
set -u; cd "$(dirname "$0")"; PYTHON=${PYTHON:-python3}; o=$(mktemp -d); bad=0; q=quick; for x in "$@"; do [ "$x" = --full ] && q=full; done
"$PYTHON" -B programs/chain_b.py proof > "$o/b.log" 2>&1; grep -q "^ALL OK" "$o/b.log" && echo "chain_b: all confirmed, controls refused" || { echo "chain_b: FAILED"; bad=1; }
"$PYTHON" -B programs/chain_a.py $q > "$o/a.log" 2>&1; { grep -q "^THEOREM 1 CONFIRMED" "$o/a.log" && grep -q "D>1 refused" "$o/a.log"; } && echo "chain_a: all confirmed" || { echo "chain_a: FAILED"; bad=1; }
"$PYTHON" -B programs/small_lattices.py > "$o/s.log" 2>&1; { [ "$(grep -c "must exceed.*True" "$o/s.log")" = 2 ]; } && echo "small_lattices: consistent (floating point)" || { echo "small_lattices: FAILED"; bad=1; }
"$PYTHON" -B programs/chain_c.py > "$o/c.log" 2>&1; grep -q "^ALL OK" "$o/c.log" && echo "chain_c: all rows confirmed" || { echo "chain_c: FAILED"; bad=1; }
"$PYTHON" -B programs/ring_of_four.py > "$o/r.log" 2>&1; grep -q "^CONSISTENT" "$o/r.log" && echo "ring_of_four: consistent (floating point)" || { echo "ring_of_four: FAILED"; bad=1; }
[ "${*/--keep/}" != "$*" ] && cp "$o/a.log" logs/chain_a.log && cp "$o/b.log" logs/chain_b.log && cp "$o/s.log" logs/small_lattices.log && cp "$o/c.log" logs/chain_c.log && cp "$o/r.log" logs/ring_of_four.log
[ $bad = 0 ] && echo "VERIFIED" || echo "NOT VERIFIED"; exit $bad
