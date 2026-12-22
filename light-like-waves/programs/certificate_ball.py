"""Lemma 4.1 (certificate), program (a): ball arithmetic, uniform grid.

With  w(n) = <n| exp((k/2)(T+T*) - v m^2) |0>  on l^2(Z)  and  q(n) = exp(-s n^2/2) w(0)/w(n)
the program proves  sum_n q(n) e^{inx} > 0  for all real x.   Lemma 4.1 is the case k = 16, v = 0.15, s = 2/5.

Method: exponential of the matrix on |m| <= 36, plus a reflection bound for the paths that leave this set;
tail n >= 24 from w(n) >= (k/2)^n/n! exp(-v(n^2/3+n/6)); positivity from a second-order Taylor bound at 60000 points.
Three controls with wrong data must be refused.   Exit status 0 only if everything is as expected."""
import sys
from flint import arb, arb_mat, ctx
ctx.prec=220
def cert(k,v,s,N=36,n1=24,grid=60000):
    k,v,s=[arb(a)/arb(b) for a,b in (k,v,s)]; M=2*N+1
    A=arb_mat(M,M,[ (-v*(i-N)**2 if i==j else (k/2 if abs(i-j)==1 else arb(0))) for i in range(M) for j in range(M)]); E=A.exp()
    def leak(n):
        j=2*(N+1)-n; return 2*(k/2)**j/arb(j).fac()*(k*k/4/(j+1)).exp()
    w=[E[N+n,N].union(E[N+n,N]+leak(n)) for n in range(n1)]
    q=[(-s*n*n/2).exp()*w[0]/w[n] for n in range(n1)]
    def t(n): return w[0]*arb(n).fac()*(2/k)**n*(-(s/2-v/3)*n*n+v*n/6).exp()
    r=t(n1+1)/t(n1); r2=t(n1+2)/t(n1+1)
    if not (r<arb(1)/2 and r2<r): return None
    tail=2*t(n1)*2
    B2=sum((2*n*n*q[n] for n in range(1,n1)),arb(0)); d=arb.pi()/grid/2; low=None
    for i in range(grid):
        x=arb.pi()*(2*i+1)/(2*grid); f=q[0]; g=arb(0)
        c1,s1=x.cos(),x.sin(); c,sn=arb(1),arb(0)
        for n in range(1,n1):
            c,sn=c*c1-sn*s1,sn*c1+c*s1; f+=2*q[n]*c; g+=2*n*q[n]*sn
        l=float((f-abs(g)*d-B2*d*d/2-tail).lower()); low=l if low is None else min(low,l)
        if low<=0: break
    return low
if __name__=='__main__':
    low=cert((16,1),(15,100),(4,10)); ok=bool(low and low>0)
    print('k=16 v=0.15 s=2/5: lower bound of the series %.4e'%(low or 0),'-> positive' if ok else '-> NOT PROVED',flush=True)
    for name,p in (('s=1/16',((16,1),(15,100),(1,16))),('v=0.6',((16,1),(6,10),(4,10))),('k=8',((8,1),(15,100),(4,10)))):
        r=cert(*p,grid=20000); bad=bool(r and r>0); ok=ok and not bad
        print('control',name,'->','ACCEPTED (an error)' if bad else 'refused',flush=True)
    print('RESULT certificate_ball:','VERIFIED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
