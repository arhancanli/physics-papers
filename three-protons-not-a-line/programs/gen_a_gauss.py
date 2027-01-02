# Gauss-Laguerre and Gauss-Legendre nodes and weights as enclosures (double + radius), M=8,12,16
from flint import arb, fmpq_poly, arb_poly, ctx, fmpq
ctx.prec=300
import numpy as np
def refine(p,x0):
    dp=p.derivative(); x=arb(x0)
    for _ in range(12): x=arb((x-p(x)/dp(x)).mid())
    r=arb(0,1e-40); X=x+r; N=x-p(x)/dp(X); assert X.contains(N) and r.rad()>0; return N   # interval Newton: exactly one root in X
def lag(n):
    a=fmpq_poly([1]);b=fmpq_poly([1,-1])
    for k in range(1,n): a,b=b,((2*k+1)*b-fmpq_poly([0,1])*b-k*a)/(k+1)
    return b if n>0 else a
def leg(n):
    a=fmpq_poly([1]);b=fmpq_poly([0,1])
    for k in range(1,n): a,b=b,((2*k+1)*fmpq_poly([0,1])*b-k*a)/(k+1)
    return b
out=open("gausstab.h","w"); out.write("struct GN{double x,xr,w,wr;};\n")
def dump(name,rows):
    out.write("static const GN %s[]={\n"%name)
    for x,w in rows:
        f=lambda v:(lambda d:"%s,%s"%(d.hex(),(abs(d)*2.3e-16).hex()))(float(v))
        for v in (x,w): assert abs(v-arb(float(v)))<abs(float(v))*2.25e-16
        out.write("{%s,%s},\n"%(f(x),f(w)))
    out.write("};\n")
for n in (8,12,16):
    L=lag(n); L1=lag(n+1); pl=arb_poly(L); q=arb_poly(L1); xs=[refine(pl,x) for x in np.polynomial.laguerre.laggauss(n)[0]]; ws=[x/((n+1)**2*q(x)**2) for x in xs]; assert abs(sum(ws)-1)<1e-30; dump("LA%d"%n,list(zip(xs,ws)))
    P=leg(n); pp=arb_poly(P); d=pp.derivative(); xs=[refine(pp,x) for x in np.polynomial.legendre.leggauss(n)[0]]; ws=[2/((1-x*x)*d(x)**2) for x in xs]; assert abs(sum(ws)-2)<1e-30; dump("LE%d"%n,list(zip(xs,ws)))
out.close(); print("gauss ok")
