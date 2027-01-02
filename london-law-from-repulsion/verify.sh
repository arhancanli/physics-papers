#!/bin/sh
# 1. Compares every file with SHA256SUMS and refuses damaged, missing or empty files and programs that are not in the list. 2. Runs the floating point tests one after the other
# (Python 3 with numpy and scipy, about two minutes, below 280 MB) and looks for the results and for the controls that have to fail.
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program. New logs go to a temporary folder; the reference logs are in programs/logs.
cd "$(dirname "$0")" || exit 1
P="${PYTHON:-python3}"; bad=0; out=$(mktemp -d) || exit 1
"$P" -I -B - <<'E' || { echo "REFUSED: the files are not those of the release"; exit 2; }
import hashlib, os, sys
try: rows=[l.rstrip('\n').split('  ',1) for l in open('SHA256SUMS') if l.strip()]
except OSError as e: sys.exit("no SHA256SUMS: %s"%e)
names=[r[1] for r in rows if len(r)==2]; need=['LICENSE','README.md','london-law-from-repulsion.pdf','london-law-from-repulsion.tex','verify.sh']+['programs/%s.py'%x for x in ('spins','shapes','open_row','twist','folded')]
if len(names)!=len(rows) or set(need)-set(names): sys.exit("SHA256SUMS is incomplete")
for d,_,fs in os.walk('.'): # a module beside the programs would be loaded in the place of numpy
    for f in fs:
        n=os.path.relpath(os.path.join(d,f),'.')
        if f.endswith(('.py','.pyc','.so','.pth','.dylib','.pyd')) and n not in names: sys.exit("not in the list: "+n)
for h,n in rows:
    try: d=open(n,'rb').read()
    except OSError: sys.exit("missing: "+n)
    if not d: sys.exit("empty: "+n)
    if hashlib.sha256(d).hexdigest()!=h: sys.exit("damaged: "+n)
print("PASS checksums of %d files"%len(rows))
E
cd programs || exit 1
go() { # LOGNAME "texts that must occur, separated by @" program arguments
 l="$out/$1.log"; name="$1"; want="$2"; shift 2
 $RUN "$P" -B "$@" > "$l" 2>&1; r=$?; ok=1
 [ $r -eq 0 ] && grep -q "^peak" "$l" && ! grep -qE "Traceback|STOP|nan" "$l" || ok=0
 old="$IFS"; IFS=@; set -f; for w in $want; do grep -qE "$w" "$l" || ok=0; done; set +f; IFS="$old"
 if [ $ok -eq 1 ]; then echo "PASS $name"; else echo "FAIL $name (exit $r, see $l)"; bad=1; fi
}
go stokes 'largest 0\.[0-9]+ \(must be <= 1\); control with 0\.1 in the place of 2: [1-9]' spins.py stokes
go slab '^crystal .*: 0\.088. 0\.314. 0\.58.. 0\.81..;@^control: al=6 .*: 0\.000. 0\.00.. 0\.00.. 0\.00..;@^control: bulk detuned by 4 .*: 0\.000. 0\.00.. 0\.00.. 0\.00..;' spins.py slab
go sheet '^crystal.*J0=3\.0.*gain/London gain 1\.0.., gain/vacuum gain 0\.41@^control: detuned by 4.*J0=3\.0.*gain/vacuum gain 0\.99@^control: al=6.*J0=3\.0.*gain/vacuum gain 0\.99' spins.py sheet
go open_row '^mu0 -18\.6 lambda 0\.004@^largest: 0\.[3-9].* 0\.000 0\.000 0\.000$@^mu0 0\.0 lambda 0\.001' open_row.py
go twist '^symmetric cell, mean of w = 0 +0\.02.* +0\.006. +0\.001.@^control: symmetric cell, mean of w not 0 +11[0-9]@^control: unequal site energies, mean 0 +-10\.' twist.py
go columns '^columns crystal .*holds$@^columns control: shifts without the sign .*VIOLATED$@^columns control: wrong sign of the repulsion .*VIOLATED$' shapes.py columns
go shape '= 8, .*, crystal .*: 1\.0.( 1\.0.)+ @= 8, .*control al=6 .*: [2-9]\.[0-9.]+( [2-9]\.[0-9.]+)+ @= 8, .*control detuned by 4 .*: [2-9]\.[0-9.]+( [2-9]\.[0-9.]+)+ ' shapes.py shape
go hops 'one good, one at the breaking flux .*001: +-[0-9]{2,3}\.[0-9]+ +-[0-9]{2,3}\.[0-9]+ +-[0-9]{2,3}\.@CONTROL both at the breaking flux .*001: +-[0-9]{3}\.[0-9]+ +-[0-9]{3}\.[0-9]+ +-[0-9]{4}\.' shapes.py hops
go folded '^folded crystal n=3: \(216, \[6\], 0, True, True, .*\(-1\.0, 0\.0\)\]\)$@^control: back copy not joined: \(216, \[4, 5, 6\], 0, False@^folded crystal +H=0\.20 .* D 0\.81@^folded crystal +H=0\.02 .* D 0\.80@^control: density wave .* D 0\.99@^control: detuned .* D 0\.99@^control: back faces not turned .* D -?0\.0000 ' folded.py
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
