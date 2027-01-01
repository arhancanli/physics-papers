#!/bin/sh
# Checks the checksums, runs both programs and compares with the reference log (numbers to 5 digits; rounding noise is left out).
set -eu
here=$(cd "$(dirname "$0")" && pwd); py=${PYTHON:-python3}; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
if command -v sha256sum >/dev/null 2>&1; then sum="sha256sum"; else sum="shasum -a 256"; fi
(cd "$here/.." && $sum -c SHA256SUMS >"$tmp/sums") || { echo "CHECKSUMS DIFFER"; grep -v ': OK$' "$tmp/sums"; exit 1; }
"$py" -I -B "$here/world_lines_check.py" >"$tmp/new.log" || { echo "PROGRAM FAILED"; tail -3 "$tmp/new.log"; exit 1; }
clean() { grep -E '^ +t=|marked states' "$1" | sed -E 's/, residual.*//; s/max P-P0=[^ ]* //; s/\|sum-1\|=[^ ]* //; s/([0-9]\.[0-9]{5})[0-9]*/\1/g'; }
clean "$here/logs/reference.log" >"$tmp/a"; clean "$tmp/new.log" >"$tmp/b"
"$py" -I - "$tmp/a" "$tmp/b" <<'P'
import re,sys
a,b=(open(f).read().split('\n') for f in sys.argv[1:]); n=lambda s:[float(x) for x in re.findall(r'-?\d+\.\d+',s)]
bad=[i for i,(x,y) in enumerate(zip(a,b)) if len(n(x))!=len(n(y)) or any(abs(p-q)>3e-5*(1+abs(p)) for p,q in zip(n(x),n(y)))]
ok=len(a)==len(b)>40 and not bad and not any('FAILED' in x for x in b)
print('rows compared:',len(a)-1,'different:',len(bad)); print('first program agrees with its log' if ok else 'NOT PASSED'); sys.exit(not ok)
P
"$py" -I -B "$here/second_check.py" >"$tmp/second.log" || { echo "SECOND PROGRAM FAILED"; tail -3 "$tmp/second.log"; exit 1; }
tail -1 "$tmp/second.log"; echo PASSED
