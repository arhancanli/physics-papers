"""Third program for Proposition 10.2, written separately: other coordinates (y=sin^2(p/2), graded mesh) for J(eta), interval arithmetic
with rational numbers for the certificate.  usage: python3 certificate_3.py"""
import sys
import numpy as np, math
from fractions import Fraction as Fr
def J(eta,n):
    t=np.linspace(0,1,n+1); th=np.pi*(t-np.sin(2*np.pi*t)*0.08)/2*1.0      # graded mesh in p/2 (finer near 0 and pi)
    p=2*th; p[0]=0; p[-1]=np.pi; y=np.sin(p/2)**2; m=np.diff(p)/np.pi; g=y*(1-y); g[0]=g[-1]=0; gl=np.minimum(g[:-1],g[1:]); yl=y[:-1]; tot=0.; hole=0.
    for i in range(n):
        A=eta-(2/3)*(yl[i]+yl[:,None]+yl[None,:]); W=4*(gl[i]+gl[:,None]+gl[None,:]); ok=A>0; z=ok&(W<=0)
        k=ok&~z; tot+=(A[k]**1.5/np.sqrt(W[k])*(m[i]*m[:,None]*m[None,:])[k]).sum()
        # cells with W=0 on the lower bound: each component touches 0 or pi. Cell inside a cube of side d at the zero: int w^{-1/2} <= (3pi/4)d^2 (d/sin d)
        if z.any():
            d=max(p[1],np.pi-p[-2]); hole+=(A[z]**1.5).sum()*(3*np.pi/4)*d*d*(d/math.sin(d))/np.pi**3
    return (tot+hole)*(1+1e-10)
def Jfloat(eta,n=64):                                       # value (not a bound): singularity at 0 removed by spherical coordinates, corners by plain midpoint
    N=300; q=(np.arange(N)+.5)*np.pi/N; c=(1-np.cos(q))/3; s=np.sin(q)**2; r=0.
    for i in range(N):
        A=eta-c[i]-c[:,None]-c[None,:]; W=s[i]+s[:,None]+s[None,:]; r+=(np.where(A>0,A,0)**1.5/np.sqrt(W)).sum()
    return r/N**3
v={}
for nme,e,cl in ((Fr(2,3),2/3,Fr(309,10000)),(Fr(4,5),.8,Fr(567,10000)),(Fr(9,10),.9,Fr(823,10000))):
    b=J(e,300); v[nme]=b<=float(cl); print('J(%s): upper sum %.6f, midpoint value %.6f, used %.4f, ok %s'%(nme,b,Jfloat(e),float(cl),v[nme]),flush=True)
class I:                                                    # rational intervals
    def __init__(s,a,b=None): s.a=Fr(a); s.b=Fr(a if b is None else b)
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); c=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return I(min(c),max(c))
    __rmul__=__mul__
def sq(x): r=Fr(math.isqrt(int(x*10**24))+1,10**12); assert r*r>=x; return r          # upper bound of a square root
J23=Fr(309,10000); JJ={Fr(2,3):J23,Fr(4,5):Fr(567,10000),Fr(9,10):Fr(823,10000)}; allok=all(v.values()); s0=Fr(1,25)
def row(a,b,eta,chi,kind,end,n=400):
    worst=None
    for i in range(n):
        x,z=a+(b-a)*Fr(i,n),a+(b-a)*Fr(i+1,n); r=I(x,z); gr=(1-r) if end=='low' else I(1); zb=1-2*r
        if eta is None:                                      # all terms divided by rho^2, eta=5rho/2, G=rho*gr
            # (eta rho-(rho-G))/rho^2 = 5/2-(1-gr)/rho ; low: 3/2, high: 5/2 ; M/rho: low 33-60rho, high: 39-60rho
            lead=I(Fr(3,2)) if end=='low' else I(Fr(5,2)); Mr=(33-60*r) if end=='low' else (39-60*r)
            jj=J23*Fr(225,16)*sq(Fr(15,4))*sq(z)             # J<=J(2/3)(15rho/4)^{5/2}, divided by rho^2
            lo=(lead-gr*Mr*(1/(4*chi*chi))-I(0,Fr(2,3)*chi*jj)-s0*Fr(5,2)*(1-r)).a
        else:
            g=r*gr; f=zb*gr
            M={'i+':12*g-6*(1-eta)*(1-4*r)+6*f,'i-':12*g+6*(4*r-1)+6*f,'s':8-12*g+6*f}[kind]
            lo=(eta*r-r+g-g*M*(1/(4*chi*chi))-Fr(2,3)*chi*JJ[eta]-s0*eta*r*(1-r)).a
        worst=lo if worst is None else min(worst,lo)
    return worst
R=[(Fr(0),Fr(6,25),None,Fr(17,5),'i+'),(Fr(6,25),Fr(1,4),Fr(2,3),Fr(14,5),'i+'),(Fr(1,4),Fr(17,50),Fr(2,3),Fr(3),'i-'),(Fr(17,50),Fr(39,100),Fr(2,3),Fr(33,10),'s'),(Fr(39,100),Fr(43,100),Fr(4,5),Fr(13,5),'s'),(Fr(43,100),Fr(1,2),Fr(9,10),Fr(23,10),'s')]
for a,b,eta,chi,k in R:
    for end in (('low',) if k=='s' else ('low','high')):
        w=row(a,b,eta,chi,k,end); allok&=w>0; print('rho in [%s,%s] %s end %s: lower bound %.6f%s %s'%(a,b,k,end,float(w),' (over rho^2)' if eta is None else '',w>0))
print('RESULT PASS' if allok else 'RESULT FAIL'); sys.exit(0 if allok else 1)
