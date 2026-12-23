"""How the certificates were found: a convex program in floating point (cvxpy, solver Clarabel).  No part of the proof; what counts is the exact
check of the rounded coefficients.  usage: python3 search_certificates.py H,ELL ...   example: 0.60,0 0.60,0.2"""
import json,sys,warnings,numpy as np,cvxpy as cp
warnings.filterwarnings('ignore')
from numpy.polynomial import chebyshev as Ch
U=10**9
def solve(h,ell=0.,nb=12,nl=12,N=300,eta=1e-4,eta2=2e-6,zero=False):
    s=.5*(1-np.cos(np.linspace(0,np.pi,N))); x=2*s-1
    der=lambda n:np.stack([Ch.chebval(x,Ch.chebder(np.eye(n+1)[k]))*2 if k else 0*x for k in range(n+1)],1)
    Tb=Ch.chebvander(x,nb); dTb=der(nb); Tl=Ch.chebvander(x,nl)
    xg,wg=np.polynomial.legendre.leggauss(40); sg=.5*(xg+1); I=2*(wg/2*sg)@Ch.chebvander(xg,nl)
    B=cp.Variable(nb+1); L=cp.Variable(nl+1); c=cp.Variable(); b=Tb@B; l=Tl@L
    if zero: # b = s*beta, everything divided by s
        a=cp.multiply(1-2*s*s,b)+cp.multiply(1-s*s,b+cp.multiply(s,dTb@B))+8*s*(1-s*s); rhs=2*h-c
    else:
        a=cp.multiply(1-2*s*s,b)+cp.multiply(s*(1-s*s),dTb@B)+8*s*s*(1-s*s); rhs=2*h*s*s-c
    t1=cp.Variable(N);t2=cp.Variable(N)
    cons=[I@L==ell,l<=1-eta,l>=-1+eta,cp.SOC(t1+(1-l),cp.vstack([a+b,t1-(1-l)]),axis=0),cp.SOC(t2+(1+l),cp.vstack([a-b,t2-(1+l)]),axis=0),t1+t2<=rhs-eta2]
    P=cp.Problem(cp.Maximize(c),cons); P.solve(solver=cp.CLARABEL)
    return float(c.value),B.value,L.value
if __name__=="__main__":
    for arg in sys.argv[1:]:
        h,ell=arg.split(','); z=h=='0.802'; c,B,L=solve(float(h),float(ell),zero=z); ci=0 if z else int(np.floor((c-1e-6)*1e6)); assert not z or c>=0
        print(json.dumps(dict(h=h,ell=ell,c=ci,b=[int(round(v*U)) for v in B],lam=[int(round(v*U)) for v in L][1:],zero=z)),flush=True)
