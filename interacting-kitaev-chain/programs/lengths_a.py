# Program A for the lengths in the tables.  Reads rows.json: [lam, g, m, phi, theta, L0, l0, M0] with phi an upper bound for phi_0 (decimals as strings).
# Ball arithmetic (Arb).  Checks: theta <= arccosh(1/phi)/10;  L0, l0, M0 are the smallest integers L >= 2, l >= 1, M >= 20 with
#   2 (g+lam e^theta) e^{-theta(L-9)} < m,   exp(eta_l)-1 <= 1/10,   2 [(g+lam) e^{-theta(M-10)} + lam e^{-theta(M-11)}] < m.
import json, os, sys
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
ctx.prec=100
A=lambda s: arb(fmpq(Fr(s).numerator,Fr(s).denominator)); ok=True
for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rows.json'))):
    lam,g,m,phi,th=[A(x) for x in r[:5]]; L0,l0,M0=r[5:]; E=lambda k:(-th*k).exp()
    split=lambda L:2*(g+lam*th.exp())*E(L-9); eta=lambda l:2*(1+(1+4*(g+lam)**2).sqrt())*E(l-7)/(1-E(1)); ring=lambda M:2*((g+lam)*E(M-10)+lam*E(M-11))
    t=[bool(th<=(1/phi).acosh()/10), bool(split(L0)<m) and (L0==2 or bool(split(L0-1)>=m)), bool(eta(l0).exp()-1<=A('1/10')) and (l0==1 or bool(eta(l0-1).exp()-1>A('1/10'))), bool(ring(M0)<m) and (M0==20 or bool(ring(M0-1)>=m))]
    ok&=all(t); print('lam=%s g=%s m=%s phi=%s theta=%s L0=%d l0=%d M0=%d %s'%(*r,'OK' if all(t) else t))
print('RESULT lengths_a '+('OK' if ok else 'FAIL')); sys.exit(not ok)
