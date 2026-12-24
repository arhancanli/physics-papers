# Final inequalities (Section 7) in rational arithmetic: joins the lower bounds of one hole and the upper bounds of two holes for all J of the ranges.
# usage: final.py CERTIFICATES ROWS_LOG PAIR_FILE [lower x | drop NAME]
#   ROWS_LOG: output of chain1/rows or chain2/rows.py for the 33 certificates; PAIR_FILE: output of chain1/pair.py, or the joined output of chain2/pair
#   controls: "lower x" lowers every one-hole bound by x, "drop NAME" ignores one certificate; both must end with RESULT False
import sys, re, math, os
from fractions import Fraction as Fr
D,rows,pairs=sys.argv[1:4]; ctl=sys.argv[4:]; low=Fr(ctl[1]) if ctl[:1]==['lower'] else Fr(0); drop=ctl[1] if ctl[:1]==['drop'] else None
CLAIM={'0.01':('0.5','0.55','0.15'),'0.02':('0.52','0.7','0.14'),'0.05':('0.68','1.2','0.13'),'0.1':('1.15','inf','0.15'),'0.13':('2.0','inf','0.09')}   # lam0: J from, to, delta
ok=set(re.findall(r'^RESULT (c_\S+\.txt) .* OK\s*$',open(rows).read(),re.M)); bad=re.findall(r'^RESULT (c_\S+\.txt) .* FAIL',open(rows).read(),re.M)
eps={}
for f in ok:
    if f==drop: continue
    l,j=f[2:-4].split('_'); w=open(os.path.join(D,f)).readline().split(); assert (Fr(w[3]),Fr(w[2]))==(Fr(l),Fr(j)),f
    eps[Fr(l),Fr(j)]=Fr(w[5])+Fr(j)-Fr(1,10**6)-low                       # the programs allow 1e-6 below the claimed value
up={}; rest={}
for x in open(pairs):
    if x.startswith('PAIR'): w=x.split(); up[Fr(w[2]),Fr(w[4]),Fr(w[5])]=(w[7],Fr(w[9]),Fr(w[10]))
    if x.startswith('REST'): rest[Fr(x.split()[2])]=Fr(re.search(r'upper/J (\S+)',x).group(1))
def sq(x): return Fr(math.isqrt(x.numerator*10**24//x.denominator)+1,10**12)  # >= sqrt(x)
good=not bad
for l0,(a0,b0,cl) in CLAIM.items():
    l=Fr(l0); at=Fr(a0); worst=None; n=0
    iv=sorted((a,b) for (m,a,b) in up if m==l and a>=at)
    for a,b in iv:
        if a!=at or (l,a) not in eps or (l,b) not in eps: print('GAP lam0 %s at J=%g'%(l0,at)); good=False; break
        kind,ua,ub=up[l,a,b]; ua/=a; ub/=b; da=2*eps[l,a]/a-ua; db=2*eps[l,b]/b-ub; c=max(Fr(0),(sq(b/a)-1)*(ub-ua)); d=a*min(da,db-c)     # Lemma 17
        print('INTERVAL lam0 %s J %g %g kind %s eps %.5f %.5f upper %.5f %.5f ends %.4f %.4f delta %.4f'%(l0,a,b,kind,eps[l,a]-Fr(1,200000),eps[l,b]-Fr(1,200000),ua*a,ub*b,da*a,db*b,d-Fr(1,20000)))
        worst=d if worst is None else min(worst,d); at=b; n+=1
    if n==0: good=False; continue
    if b0=='inf':
        r=2*eps[l,at]/at-rest[l] if (l,at) in eps else Fr(-1); print('REST lam0 %s J >= %g: 2 eps/J >= %.4f, two holes at rest <= %.4f J, delta >= %.4f J'%(l0,at,(2*eps[l,at]/at if (l,at) in eps else 0),rest[l],r)); worst=min(worst,r*at)
    elif at<Fr(b0): print('GAP lam0 %s: range ends at %g'%(l0,at)); good=False
    t=worst>=Fr(cl); good&=t; print('THEOREM lam0 %s, J from %s to %s: delta >= %s needed, %.4f found: %s'%(l0,a0,b0,cl,worst-Fr(1,20000),t))
print('certificates used %d'%len(eps)); print('RESULT %s'%good); sys.exit(0 if good else 2)
