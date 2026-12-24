# DECIDE A: Theorem A from the sums of a trial state and the lower bounds for two holes, with fractions (Section 5 of the paper).
# In the plane (J, K=J(1+g)) the two-hole energy is concave and the energy of a fixed trial state is affine: positive at the corners means positive inside.
# usage: decide_a.py SUMS BOUNDLOG... [drop=J:g] [lower=x]      drop and lower are controls: a missing bound, bounds lowered by x; both must give RESULT False
import sys,re
from fractions import Fraction as Q
low={};S={};files=[a for a in sys.argv[2:] if '=' not in a];opt=dict(a.split('=') for a in sys.argv[2:] if '=' in a)
for f in files:
    for l in open(f):
        m=re.match(r'v? ?J (\d+)/1000 g (-?\d+) eta -(\d+)/10000.* PROVED',l)
        if m and 'NOT PROVED' not in l:
            j,g,e=map(int,m.groups());J=Q(j,1000);v=2*J*(1+g)-Q(e,10000)-Q(opt.get('lower','0'));low[(J,g)]=max(v,low.get((J,g),v))
if 'drop' in opt:
    a,b=opt['drop'].split(':');del low[(Q(a),int(b))]
for l in open(sys.argv[1]):
    m=re.search(r'(four_\S+)\.txt.* N (\d+) T (-?\d+) B (\d+) A (\d+)',l)
    if m:S[m[1]]=tuple(map(int,m.groups()[1:]))
def E(X,J,g):                                   # energy above E(0)
    N,T,B,A=S[X];return (-T+J*B/2+J*(1+g)/4*(16*N-A))/Q(N)
def d4(x):                                      # four decimals, rounded down
    n=x*10**4//1;return ('-' if n<0 else '')+'%d.%04d'%divmod(abs(n),10**4)
name=lambda x:str(int(x)) if x.denominator==1 else str(float(x))
g1=[Q(x) for x in ('0.9','1','1.25','1.5','2','3','4','6','9','13')];ok=len(S)>0
reg=[('g=1 J=0.9..1',[(g1[0],1),(g1[1],1)])]+[('-1<=g<=1 J=%s..%s'%(name(a),name(b)),[(a,1),(a,-1),(b,1),(b,-1)]) for a,b in zip(g1[1:],g1[2:])]
for a,b in zip(reg,reg[1:]):assert a[1][-1][0]==b[1][0][0]             # no gap in J
for n,c in reg:
    miss=[p for p in c if p not in low]
    if miss:print(n,'MISSING BOUND',[(name(a),b) for a,b in miss]);ok=False;continue
    best=max(S,key=lambda X:min(2*low[p]-E(X,*p) for p in c));m=min(2*low[p]-E(best,*p) for p in c);ok&=m>0
    print('TABLE %-22s %-12s'%(n,best),' '.join(d4(2*low[p]-E(best,*p)) for p in c));ok or print('margin not positive')
J=g1[-1]                                        # g=1, J>=13: E2-E0-7J/2 does not decrease; the trial energy must grow by at most 7 per unit of J
if (J,1) in low and S:
    X=max(S,key=lambda X:2*low[J,1]-E(X,J,1));N,T,B,A=S[X];sl=(Q(B,2)+Q(16*N-A,2))/N;m=2*low[J,1]-E(X,J,1);ok&=m>0 and sl<=7
    print('TABLE %-22s %-12s'%('g=1 J>=13',X),d4(m),'slope %.4f <= 7'%float(sl))
else:print('g=1 J>=13 MISSING BOUND');ok=False
for p in sorted(low):print('LOWER J=%s g=%d: E2-E0 >= %s'%(name(p[0]),p[1],'%.4f'%float(low[p])))
print('RESULT',ok);sys.exit(0 if ok else 2)
