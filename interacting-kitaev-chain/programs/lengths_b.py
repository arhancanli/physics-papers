# Program B for the lengths in the tables, in rational arithmetic; same input and same statements as lengths_a.py, written separately.
# exp of a rational number is enclosed between two rationals by its Taylor polynomial and the bound x^n/n! * 2 for the rest (0 <= x <= 1/2), then squared up.
import json, math, os, sys
from fractions import Fraction as Fr
def rnd(x,up): q=10**45; return Fr(-((-x.numerator*q)//x.denominator) if up else (x.numerator*q)//x.denominator,q)
def ex(x):
    if x<0: a,b=ex(-x); return rnd(1/b,False),rnd(1/a,True)
    k=0
    while x>Fr(1,2): x/=2; k+=1
    t=s=Fr(1)
    for n in range(1,30): t=t*x/n; s+=t
    a,b=rnd(s,False),rnd(s+2*t,True)
    for _ in range(k): a,b=rnd(a*a,False),rnd(b*b,True)
    return a,b
def root(x,up):                                   # square root of a rational, rounded
    q=10**40; r=math.isqrt(x.numerator*q*q//x.denominator)
    return Fr(r+(1 if up else 0),q)
ok=True
for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rows.json'))):
    lam,g,m,phi,th=[Fr(x) for x in r[:5]]; L0,l0,M0=r[5:]; lo,hi=ex(10*th); c=(hi+1/lo)/2                 # upper bound for cosh(10 theta)
    split=lambda L:tuple(2*(g*a+lam*b) for a,b in zip(ex(-th*(L-9)),ex(-th*(L-10))))
    ring=lambda M:tuple(2*((g+lam)*a+lam*b) for a,b in zip(ex(-th*(M-10)),ex(-th*(M-11))))
    def edge(l):
        a,b=ex(-th*(l-7)); p,q=ex(-th); w=1+4*(g+lam)**2
        lo,hi=2*(1+root(w,False))*a/(1-p),2*(1+root(w,True))*b/(1-q); return ex(lo)[0]-1,ex(hi)[1]-1
    t=[c*phi<=1, split(L0)[1]<m and (L0==2 or split(L0-1)[0]>=m), edge(l0)[1]<=Fr(1,10) and (l0==1 or edge(l0-1)[0]>Fr(1,10)), ring(M0)[1]<m and (M0==20 or ring(M0-1)[0]>=m)]
    ok&=all(t); print('lam=%s g=%s m=%s phi=%s theta=%s L0=%d l0=%d M0=%d %s'%(*r,'OK' if all(t) else t))
print('RESULT lengths_b '+('OK' if ok else 'FAIL')); sys.exit(not ok)
