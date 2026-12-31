"""SECOND PROGRAM for the constants of section 4 and 9 (minima from the roots of the derivative instead of a grid; series against elements as an enclosure on all of [29,60] instead of 101 radii). usage: glueb.py SER SOL"""
import sys, os, numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import core2; core2.GAUGE=1.; from core2 import Background
from numpy.polynomial import legendre as Lg, polynomial as Po
ser=np.load(sys.argv[1]); bg=Background(sys.argv[2]); om=bg.om; eta=.8; lo,hi,fv=-20.76,9.92,10.46; s=-(lo+hi)/2; half=(hi-lo)/2
def least(c,q):                                            # min over p>=0 of |(p^2+c)+i max(q-2 eta p,0)|
    f=lambda p: np.hypot(p*p+c,max(q-2*eta*p,0.)); r=Po.polyroots([-4*eta*q,4*c+8*eta**2,0,4]); c_=[0.,q/(2*eta)]+[float(x.real) for x in np.atleast_1d(r) if abs(x.imag)<1e-9 and x.real>0]; return min(f(p) for p in c_)*(1-1e-12)
c=s-.1-eta**2; d={}
for M in (32,40): q=om*(M+1)-om/2; d[M]=(half+fv/q)/least(c,q)                                                     # |K|<=1/(om(M+1)-om/2) on |j|>M
qs=np.arange(0,2000)*.025; ratio=max(np.hypot(q+.025,s)/least(c,q) for q in qs); w=1/c; z=1+ratio+2*eta*np.sqrt(w)+(eta**2+.8)*w; hess=z+np.sqrt(z*w)+w/4; G=half+fv/.9
cell=.0625/np.sqrt(11*10*9*8)*hess*G; disc=(np.sqrt(2)*z+3*np.sqrt(z*w))/(24*26)*G; border=8*(np.sqrt(2)*z+3*np.sqrt(z*w))/(24*26)
# series against elements: on half cells, Legendre coefficients in r of every Fourier coefficient of the difference in the angle theta+phi_series(r)
a=ser["a"][:,0].real; Q=ser["Q"][:,0]; N=int(ser["N"]); J=len(a); Phi=lambda r: a[0]*r+a[1]*np.log(r)-sum(a[i]*r**(1.-i)/(i-1) for i in range(2,J)); x,wx=Lg.leggauss(14); V=(Lg.legvander(x,13)*wx[:,None]).T*((2*np.arange(14)+1)/2)[:,None]; m=bg.m; mm=np.arange(-N,N+1); emb=np.zeros((len(m),)); keep=np.abs(mm)<=m[-1]; e60=bg.coef(60-1e-12)[1]; worst=0.
for A,Z in zip(bg.nod,bg.nod[1:]):
    if Z<=29: continue
    for h in (0,1):
        r0,E=A+(Z-A)*h/2,(Z-A)/4; D=[]; out=0.
        for t in x: r=r0+E*(1+t); u,ps=bg.coef(r); U=sum(Q[i]*r**-float(i) for i in range(J)); D.append(u*np.exp(1j*m*((ps-e60)-(Phi(r)-Phi(60.))))-U[keep]); out=max(out,np.abs(U[~keep]).sum())
        C=np.abs(V@np.array(D)); worst=max(worst,C.sum()+2*C[-2:].sum()+out)
f2=max(2*1.3/.024*2,(2*(1+1/.8*1)+4*1.3)/.03)*2; eff=f2*worst*2.2                                                    # second derivatives of f with |u|<=1.3, |v|<=1; u and v errors
q2=.5+3.2*eff; b=[.6+max(d[32],cell,disc)**2+q2**2,.6+max(d[32],cell)**2+q2**2+.0065**2,.7178**2+q2**2+d[40]**2,.4+max(d[32]**2,disc**2+border**2)+q2**2]; Cs,Cs1=[np.sqrt(.4)/w_/(1-np.sqrt(b[3])) for w_ in (.03,.02)]      # n=0: weight .03 of the unknowns s, n=1: .02 (30 Dec 2026)
print("delta(32)=%.4f delta(40)=%.4f; low modes: cells %.3f, disc %.3f, in the border rows %.3f; series-elements on [29,60] <= %.2e, effect on f_u, f_v <= %.1e"%(d[32],d[40],cell,disc,border,worst,eff))
print("squares of the norms: n<=95 %.4f; 96..139 %.4f; n>=140 %.4f; bordered region %.4f, Cs<=%.0f (n=0, weight .03), %.0f (n=1, weight .02)"%(*b,Cs,Cs1)); print("RESULT glueb: %s"%("PASS" if max(b)<1 and Cs<189.5 and Cs1<284 else "FAIL"))
