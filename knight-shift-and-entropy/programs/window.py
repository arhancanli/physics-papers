"""y(v), s(v) for one gap D, v = (D/T)^2, by quadrature, by Bessel series and (y) by a Matsubara sum; the curve Y; tests of the theorems on random gap shapes."""
import numpy as np
from numpy import pi
from scipy.special import k0,k1
Z3=1.2020569031595942; SLOPE=7*Z3/6; C0=pi**2/(12*np.log(2))
x=np.linspace(0,60,12001); w=np.full(x.size,2*x[1]); w[0]=x[1]
def ys(v):
    E=np.sqrt(x*x+v); q=np.exp(-E); f=q/(1+q); return (w*f*(1-f)).sum(),3/pi**2*(w*(np.log1p(q)+E*f)).sum()
V=np.concatenate([[0],np.geomspace(1e-4,900,1500)]); TAB=np.array([ys(v) for v in V])
Yinv=lambda s: np.interp(s,TAB[::-1,1],TAB[::-1,0])
def bes(v):
    r=np.sqrt(v); n=np.arange(1,int(60/r)+40); g=-(-1.)**n; return (g*2*n*r*k1(n*r)).sum(),3/pi**2*(g*(4*r*k1(n*r)/n+2*v*k0(n*r))).sum()
def mats(v,N=200000): o=pi*(2*np.arange(N)+1); return 1-2*pi*(v/(o*o+v)**1.5).sum()-v/(2*(2*pi*N)**2)*2
W=lambda k,R: k/(R+(1-R)*k)
if __name__=='__main__':
    for v in (.5,4.,30.): a,b=ys(v),bes(v); print("v %g y %.10f %.10f %.10f s %.10f %.10f"%(v,a[0],b[0],mats(v),a[1],b[1]))
    print("ds/dv + (3/2pi^2) y: %.1e"%max(abs((ys(v+1e-4)[1]-ys(v-1e-4)[1])/2e-4+1.5/pi**2*ys(v)[0]) for v in (.1,1.,5.,20.)))
    ly=np.log([ys(v)[0] for v in np.linspace(0,60,601)]); print("smallest second difference of ln y: %.2e (must be > 0)"%np.diff(ly,2).min())
    rng=np.random.default_rng(1); m=[9.]*2; near=[9.,0.]
    for j in range(20000):
        n=rng.integers(1,7); p=rng.dirichlet(np.ones(n)*rng.choice([.3,1,3])); i=rng.integers(0,V.size,n); y,s=p@TAB[i,0],p@TAB[i,1]; m=[min(m[0],s-y),min(m[1],y-Yinv(s))]
        R=rng.uniform(.3,2.5); assert W(Yinv(s),R)-1e-6<=W(y,R)<=W(s,R)+1e-9
        d=rng.normal(size=(n,3)); d/=np.linalg.norm(d,axis=1)[:,None]; K3=1-(p*(1-TAB[i,0]))@d**2; assert K3.min()>=Yinv(s)-1e-6 and abs(K3.sum()-2-y)<1e-9
    print("20000 random gap shapes: min(S-K) %.1e, min(K-Y(S)) %.1e; with R from .3 to 2.5 and for pinned unitary triplets no failure of the lower side"%tuple(m))
    a=ys(1e-3); print("slope at T_c %.5f, formula %.5f; 1/slope %.4f"%((1-a[0])/(1-a[1]),SLOPE,1/SLOPE))
    for F in (.35,.40,.41,.45): print("uniform gap, F = %.2f: largest K-S %.5f"%(F,(W(TAB[:,0],1/(1+F))-TAB[:,1]).max()))
    z=np.linspace(1e-9,40,400001); q=np.exp(-z); f=q/(1+q); r=f*(1-f)/(3/pi**2*(np.log1p(q)+z*f)); print("weight ratio at 0: %.5f = %.5f, falls: %s, equals 1 at z = %.4f"%(r[0],C0,(np.diff(r)<=1e-12).all(),np.interp(-1,-r,z)))
    for s in (.2,.4,.6,.8): print("Y(%.1f) = %.3f"%(s,Yinv(s)))
