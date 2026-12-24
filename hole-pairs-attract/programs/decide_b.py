# DECIDE B: Theorem A from the sums of sums_b and the bounds of program C, with fractions. usage: decide_b.py SUMS BOUNDLOG...
import sys,re
from fractions import Fraction as Q
S={};low={}
for l in open(sys.argv[1]):
    m=re.match(r'CHECK (\S+)\.txt .* N (\d+) T (\d+) B (\d+) A (\d+)$',l.strip())
    if m:S[m[1]]=tuple(int(z) for z in m.groups()[1:])
for f in sys.argv[2:]:
    for l in open(f):
        m=re.match(r'J (\S+) g (\S+) eta (\S+): .* PROVED$',l.strip())
        if m and 'NOT PROVED' not in l:
            J,g,e=map(Q,m.groups());v=2*J*(1+g)+e;low[J,g]=max(low.get((J,g),v),v)
def ex(X,J,K,n=4):   # energy above E(0) of the trial state, affine in (J,K=J(1+g))
    N,T,B,A=S[X];return Q(-T,N)+J*Q(B,2*N)+K*(4*n-Q(A,N))/4
grid=[Q(z) for z in '0.9 1 1.25 1.5 2 3 4 6 9 13'.split()];ok=True;four=[k for k in S if k.startswith('four')]
def reg(name,c):
    global ok
    miss=[p for p in c if p not in low]
    if miss:print(name,'missing',[(float(a),int(b)) for a,b in miss]);ok=False;return
    X=max(four,key=lambda X:min(2*low[p]-ex(X,p[0],p[0]*(1+p[1])) for p in c));d=[2*low[p]-ex(X,p[0],p[0]*(1+p[1])) for p in c];ok&=min(d)>0
    print(f'{name:18s} {X:12s}',' '.join('%.5f'%float(z) for z in d),'OK' if min(d)>0 else 'FAILS')
reg('g=1 .9..1',[(grid[0],Q(1)),(grid[1],Q(1))])
for a,b in zip(grid[1:],grid[2:]):reg('%s..%s'%(float(a),float(b)),[(a,Q(1)),(a,Q(-1)),(b,Q(1)),(b,Q(-1))])
# g=1, J>=13: E2-E0-7J/2 = min of hop+(J/2)(1-a+b), non-decreasing; the trial energy must not grow faster than 7J
best=None
for X in four:
    N,T,B,A=S[X];sl=Q(B,2*N)+Q(16*N-A,2*N)
    if sl<=7 and (13,1) in low:
        d=2*low[13,1]-ex(X,Q(13),Q(26));best=max(best or (d,X,sl),(d,X,sl))
ok&=best is not None and best[0]>0;print('g=1 J>=13',best and (best[1],round(float(best[0]),4),'slope',round(float(best[2]),4)))
print('needed for the two critical points: low(.9,1) > %.5f, low(1,-1) > %.5f'%(float(min(ex(X,Q(9,10),Q(9,5)) for X in four)/2),float(min(ex(X,Q(1),Q(0)) for X in four)/2)))
for j in (1,2,3):
    X='one_%d'%j
    if X in S:
        u=ex(X,Q(j),Q(2*j),1);up=lambda z:-(int(-z*10**5//1))/10**5;print('one hole J=%d g=1: E1-E0 <= %.5f'%(j,up(u)),'; 2E1-E0-E2 <= %.5f'%up(2*u-low[Q(j),Q(1)]) if (Q(j),Q(1)) in low else '')
print('RESULT',ok);sys.exit(0 if ok else 2)
