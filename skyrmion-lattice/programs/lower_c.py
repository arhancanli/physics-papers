"""Program C, a third check of the lower certificates: the polynomials are rebuilt from Lemma 3.2 in the variable z = 1-2s^2, and all
complex roots are isolated; none lies in [0,1].  usage: python3 lower_c.py"""
import json,os
HERE=os.path.dirname(os.path.abspath(__file__))
from flint import fmpq,fmpq_poly,fmpz_poly,acb
from fractions import Fraction as Fr
s=fmpq_poly([0,1]); one=fmpq_poly([1]); z=1-2*s*s
def T(n):
    a,b=one,2*s-1
    for _ in range(n): a,b=b,2*(2*s-1)*b-a
    return a
TT=[T(k) for k in range(14)]
fr=lambda x:(lambda f:fmpq(f.numerator,f.denominator))(Fr(x))
def noroot(P):  # P>0 at 0,1 and no real root in [0,1]
    if not(P(fmpq(0))>0 and P(fmpq(1))>0): return False
    N=fmpz_poly([int(c.p) for c in (P*int(P.denom())).coeffs()])
    for g,_ in N.factor()[1]:
        for r,_m in g.complex_roots():
            r=acb(r)
            if r.imag.contains(0) and not (r.real<0 or r.real>1): return False
    return True
bad=0; recs=json.load(open(HERE+'/certificates.json'))
for o in recs:
    h=fr(o['h']); ell=fr(o['ell']); c=fmpq(o['c'],10**6)
    B=sum((fmpq(v,10**9)*TT[k] for k,v in enumerate(o['b'])),fmpq_poly([0])); l=sum((fmpq(v,10**9)*TT[k+1] for k,v in enumerate(o['lam'])),fmpq_poly([0]))
    av=lambda p:(2*s*p).integral()(fmpq(1)); l=l+(ell-av(l)); assert av(l)==ell
    b=s*B if o['zero'] else B                       # a = z b + (1-z^2)(2-b'(z)),  b'(z) = -b_s/(4s)
    a=z*b+2*(1-z*z)+s*(1-s*s)*b.derivative(); P=2*(1-l*l)*(h*(1-z)-c)-(a*a+b*b+2*l*a*b)
    if o['zero']:
        P,r=divmod(P,s*s); assert r==0*r and c==0
    ok=noroot(P) and noroot(1-l*l) and (c<0 or o['zero']); bad+=not ok
    print('h=%s ell=%s c=%s %s'%(o['h'],o['ell'],o['c']/1e6,'no root in [0,1]' if ok else 'REFUSED'),flush=True)
print('RESULT lower_c',len(recs)-bad,'of',len(recs),'certificates hold','OK' if bad==0 and len(recs)==74 else 'FAIL')
