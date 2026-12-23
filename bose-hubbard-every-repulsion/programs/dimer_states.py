# Trial states with holes and pairs of an empty and a doubly occupied site (Lemma "dimers and holes").  Every line of dimer_states.txt is  rho_s g_s k_s U_max alpha x_0 .
# With ball arithmetic (Arb) this program evaluates the bounds of the lemma at (alpha, x_0) and proves: at density rho_s, for all 0 <= U <= U_max, E/V <= -6 g_s + U k_s, and U_max <= 4/alpha.  Both sides are affine in U.
import os
from flint import arb,ctx
ctx.prec=80; H=os.path.dirname(os.path.abspath(__file__)); n=bad=0; mn=9.
for l in open(os.path.join(H,'dimer_states.txt')):
    r,g,k,um,al,x0=[arb(float(v)) for v in l.split()]; n+=1; y=1-x0; w=al*al/2; z2=w*y*y; z3=2*w*x0*y*y; b=25*w*y*y; assert b<arb(.5)
    s1=b*b/(1-b); s2=(2*b*b-b**3)/(1-b)**2                                # sums of b^j and of j b^j over j >= 2
    tail=arb(6)/5*x0*(2*s2+s1)+arb(12)/25*s1; tx=arb(6)/5*x0*s1           # sites in long paths and rings; surplus holes in long paths
    n2=n3=low=arb(0)
    for _ in range(14): up=(12*z2+45*z3)*(1-low)+tail; p2=1-2*up+(2*n2+4*n3)/6; n2,n3=6*z2*p2,15*z3*(1-3*up); low=2*n2+3*n3
    dbl=n2+n3; T=6*x0*y*p2+600*w*x0*y**3*(1-4*up); xl=x0*(1-up)+n3; xh=x0*(1-low)+15*z3*(1-low)+tx; pure=bool(x0==0)
    f=arb(1) if pure else r/(1-xl); ok=bool(r==1) if pure else bool(r<1-xh)
    for U in (arb(0),um): e=dbl*(U-4/al)-T; d=(-6*g+U*k)-f*e; ok=ok and bool(d>=0) and bool(e<1e-15); mn=min(mn,float(d.lower()))
    ok=ok and bool(um<=4/al); bad+=not ok
print('states with holes and pairs: %d, refused %d, the table is above the bound by at least %.1e'%(n,bad,mn)); print('RESULT dimer_states','OK' if n==1950 and bad==0 else 'FAIL')
