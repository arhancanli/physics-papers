"""Lemma 4.1 (certificate), program (c): ball arithmetic, adaptive subdivision of [0,pi].

Same statement as in certificate_ball.py:  w(n) = <n| exp((k/2)(T+T*) - v m^2) |0>,  q(n) = exp(-s n^2/2) w(0)/w(n),
and  sum_n q(n) e^{inx} > 0  for all real x.   Lemma 4.1 is the case k = 16, v = 3/20, s = 2/5.

Method: exponential of the matrix on |m| <= 125, error by counting steps; tail from w(n) >= (k/2)^n/n! e^{-v n^2};
second-order Taylor bound on each interval, bisected until the bound is positive.
Four controls with wrong data must be refused.   Exit status 0 only if everything is as expected.   Slowest of the three."""
import sys
from flint import arb, arb_mat, ctx
ctx.prec=420
def run(k,v,s,R=125,N0=45,maxp=20000):
    k,v,s=map(arb,(k,v,s)); n=2*R+1
    A=arb_mat(n,n,[ (k/2 if abs(i-j)==1 else (-v*(i-R)**2 if i==j else arb(0))) for i in range(n) for j in range(n)])
    E=A.exp()
    # paths leaving |m|<=R make at least R+1 steps: error in [0, sum_{j>R} k^j/j!]
    t=k**(R+1)/arb(R+1).gamma()/(R+1); err=t/(1-k/(R+2))
    w=[E[R+N,R]+err*arb(0.5,0.5) for N in range(N0+1)]
    assert all(x>0 for x in w)
    q=[(-s*N*N/2).exp()*w[0]/w[N] for N in range(N0+1)]
    pi=arb.pi()
    # tail: w(N) >= (k/2)^N/N! e^{-v N^2}; log bound b(N)
    def b(N): return (-(s/2-v)*N*N).exp()*w[0]*arb(N+1).gamma()/(k/2)**N
    if not (s/2-v>0):   # no tail bound; a positive-definite q needs |q(N)|<=q(0)=1 and nonnegative values: look for a refutation
        big=[N for N in range(1,N0+1) if q[N]>1]
        if big: return f'REFUSED (q({big[0]}) > 1)',None,0
        vals=[(float(1+2*sum((q[N]*(pi*N*i/400).cos() for N in range(1,N0+1)),arb(0))),i) for i in range(401)]
        return f'REFUSED (no tail bound; min of partial sum {min(vals)[0]:.3e} at x=pi*{min(vals)[1]}/400, last term {float(q[N0]):.1e})',None,0
    r=b(N0+2)/b(N0+1)
    if not (r<arb(0.5)): return 'REFUSED (tail)',None,0
    tail=4*b(N0+1)
    M2=2*sum((arb(N*N)*q[N] for N in range(1,N0+1)),arb(0))
    todo=[(0,0)]; cnt=0; lo=None
    while todo:
        d,i=todo.pop(); cnt+=1
        if cnt>maxp: return 'REFUSED (budget)',None,cnt
        hw=pi/2**(d+1); x0=pi*(2*i+1)/2**(d+1)
        c=[arb(1),x0.cos()]; sn=[arb(0),x0.sin()]
        for N in range(2,N0+1): c.append(2*c[1]*c[-1]-c[-2]); sn.append(2*c[1]*sn[-1]-sn[-2])
        f=1+2*sum((q[N]*c[N] for N in range(1,N0+1)),arb(0)); g=2*sum((N*q[N]*sn[N] for N in range(1,N0+1)),arb(0))
        if f+tail<0: return f'REFUSED (negative at x={float(x0):.4f}: {float(f):.3e})',None,cnt
        low=f-abs(g)*hw-M2*hw*hw/2-tail
        if low>0:
            l=float(low.lower()); lo=l if lo is None else min(lo,l)
        else: todo+= [(d+1,2*i),(d+1,2*i+1)]
    fpi=1+2*sum((q[N]*(-1)**N for N in range(1,N0+1)),arb(0))
    return 'PROVED',(lo,float(fpi),float(tail.upper()),float(q[1]),float(q[2])),cnt
from fractions import Fraction as Fr
def a(x): x=Fr(x); return arb(x.numerator)/arb(x.denominator)
r,d,cnt=run(a(16),a('3/20'),a('2/5')); ok=r=='PROVED'
print('k=16 v=3/20 s=2/5:','lower bound %.4e, value at x=pi %.4e, %d intervals -> positive'%(d[0],d[1],cnt) if ok else r,flush=True)
for nm,k,v,s in (('s=1/16',16,'3/20','1/16'),('s=8/25',16,'3/20','8/25'),('k=8',8,'3/20','2/5'),('v=3/5',16,'3/5','2/5')):
    r=run(a(k),a(v),a(s))[0]; bad=r=='PROVED'; ok=ok and not bad; print('control',nm,'->','ACCEPTED (an error)' if bad else 'refused'+r[7:],flush=True)
print('RESULT certificate_adaptive:','VERIFIED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
