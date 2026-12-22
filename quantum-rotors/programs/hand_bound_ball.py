# Closed-form bound, 1 of 2 (ball arithmetic, python-flint): positivity of the phase densities for U <= J/5000, s = 1.38, slot lengths (4,8). Not needed for the theorems.
import sys
from flint import arb, ctx
ctx.prec=200
S0=arb(138)/100   # Villain variance s=1.38 < 2 ln 2 (Lammers / AHPS delocalisation range)
def I(n,k):  # power series with a geometric tail bound, k arb
    s=arb(0); t=(k/2)**n
    for j in range(1,n+1): t=t/j
    m=0
    while m<200:
        s+=t; m+=1; t=t*(k/2)**2/(m*(m+n))
    return s+arb(0,(2*t).abs_upper())
def bounds(k1,k2,u,kind,n):
    if kind==1:
        e=2*u*(n*n*(4*k2+8*k1/3)+k1*(k1*k1+n*n).sqrt()/3); r=I(0,k1)/I(n,k1); e0=2*u*k1*k1/3
    else:
        e=2*u*(arb(16)/3*k2*n*n+arb(2)/3*k2*(k2*k2+n*n).sqrt()); r=(I(0,k2)/I(n,k2))**2; e0=2*u*arb(2)/3*k2*k2
    p=(-S0*n*n/2).exp()
    return p*r*(-e0).exp(), p*r*e.exp()   # lower, upper bound of qhat(n)
def check(k1,k2,u,verbose=True):
    ok=True; out=[]
    for kind in (1,2):
        B={n:bounds(k1,k2,u,kind,n) for n in range(1,13)}
        # tail n>=13: I0/In <= exp(n(n+1)/(2k)) <= exp(n^2/k); exponent e <= u*C*n^2 with crude C; ratio test
        k=k1 if kind==1 else k2; mult=1 if kind==1 else 2
        C=2*(4*k2+8*k1/3+k1*(k1+1)) if kind==1 else 2*(arb(16)/3*k2+k2*(k2+1))
        rate=S0/2-mult/k-u*C
        if not (rate>arb('0.1')): return False,None
        tail=(-rate*169).exp()/(1-(-rate*27).exp())
        low=1-2*B[1][1]+2*B[2][0]-2*B[3][1]-2*sum((B[n][1] for n in range(4,13)),arb(0))-2*tail
        mono=2*B[1][0]-8*B[2][1]-6*B[3][1]
        good=bool(low>0) and bool(mono>0); ok&=good; out.append((kind,low.str(8,radius=False),mono.str(6,radius=False),good))
    return ok,out
if __name__=="__main__":
    q=lambda a,b=1: arb(a)/arb(b)
    print("s<2ln2:",bool(S0<2*arb(2).log()))
    for (k1,k2,u) in ((q(4),q(8),q(1,5000)),(q(4),q(8),q(1,4000)),(q(4),q(8),q(1,500)),(q(2),q(8),q(1,5000)),(q(4),q(4),q(1,10**6))):
        print("RESULT",k1.str(4,radius=False),k2.str(4,radius=False),u.str(4,radius=False),check(k1,k2,u))
