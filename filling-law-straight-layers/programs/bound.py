"""Filling law, numbers and tests (floating point). units k = rho = T = 1 unless said otherwise.
C[U] = int_0^inf sqrt(G(u^2)) du, G(p) = int_0^1 (1-p/U(th))_+ dth.  General form for materials j that conduct and store:
B = int_0^inf min_m max_j [G_j(M^2)/m + k_j m] dM."""
import numpy as np, math
TH=(np.arange(4000)+.5)/4000
def C(U,n=4000,th=TH):
    v=U(th); top=math.sqrt(v.max()); u=(np.arange(n)+.5)/n*top
    return sum(math.sqrt(np.clip(1-x*x/v,0,None).mean()) for x in u)*top/n
def Uh(U,th=TH): return 1/np.mean(1/U(th))
def tubes(U,N=400):
    """N separate tubes, entrance held at zero, every store share 1/2, shares of the sharp design; returns the charge actually taken after T=1 (each tube integrated by itself)."""
    v=U(TH); top=math.sqrt(v.max()); H=np.cumsum(1/v)/TH.size
    M=(np.arange(20000)+.5)/20000*top*.9999; G=np.array([np.clip(1-x*x/v,0,None).mean() for x in M[::20]]); G=np.interp(M,M[::20],G)
    m=np.sqrt(G); x=np.cumsum(top*.9999/20000/m); L=x[-1]; e=np.linspace(0,L,N+1); c=.5*(e[1:]+e[:-1]); d=L/N
    Mc=np.interp(c,x,M); mc=np.interp(c,x,m); ths=np.array([TH[np.argmax(np.cumsum(1-y*y/v))] if 1-y*y/v[0]>0 else 0 for y in Mc])
    al=.5*np.interp(ths,TH,H)*Mc          # share of tube j at depth x is al_j d/m(x)
    f=np.array([al[j:].sum()*d/mc[j] for j in range(N)]); sc=max(1,(f/.5).max())   # never more than half the plane
    q=0
    for j in range(N):
        R=(d/mc[:j+1].clip(1e-9)**-1).sum()/(al[j]*d/sc)   # sum of d/(al d/m)
        tt=1/(R*.5*d); q+=.5*d*np.interp(tt,H,TH,right=1.0)
    return q,f.max()/.5
def general(mats,n=4000):
    """mats: list of (k_j, U_j as array over equal steps of h, hmax_j)"""
    top=math.sqrt(max(v.max() for k,v,h in mats if h>0)); tot=0; ms=np.exp(np.linspace(-12,12,6001))
    for M in (np.arange(n)+.5)/n*top:
        g=[h*np.clip(1-M*M/v,0,None).mean() if h>0 else 0 for k,v,h in mats]
        tot+=np.min(np.max([gj/ms+k*ms for gj,(k,v,h) in zip(g,mats)],0))
    return tot*top/n
if __name__=="__main__":
    one=lambda t:1+0*t
    print("constant U: C=%.5f  pi/4=%.5f"%(C(one),math.pi/4))
    for name,U in (("constant",one),("linear 1-.9t",lambda t:1-.9*t),("two plateaus",lambda t:np.where(t<.5,1.,.4)),("steep",lambda t:.1+np.exp(-8*t))):
        c=C(U); q=[tubes(U,N)[0] for N in (100,400,1600)]; print("%-13s C=%.4f  tubes take %.4f (100) %.4f (400) %.4f (1600)  full everywhere: pi/4 sqrt(Uh)=%.4f"%(name,c,*q,math.pi/4*math.sqrt(Uh(U))))
    h=TH; b=general([(1.,1-h,1.)]); print("one material that conducts and stores (half-space, exact 2/sqrt(pi)=1.1284): bound %.4f"%b)
    print("pore+store through the general form: %.5f"%general([(1.,h*0+1,0.),(0.,h*0+1,1.)]))
    print("CONTROL conductivity understated by 1.5: bound %.4f must fall below the exact 1.1284: %s"%(general([(1/1.5,1-h,1.)]),general([(1/1.5,1-h,1.)])<1.1284))
