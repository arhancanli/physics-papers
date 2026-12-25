# Third set of programs, another method. In-plane sum by an Ewald sum over point dipoles in space + smearing to order r0^2 + self field of one atom as an integral;
# stack of M = 2^j layers by layer doubling (scattering matrices with evanescent channels), M up to 2^20; Bloch number as an eigenvalue of one layer.
import os, sys, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, mem
rss=lambda limit=0: mem()
from scipy.special import jv, erfc
from scipy.linalg import eig
def gh(x):
    x=np.maximum(np.abs(np.asarray(x,float)),1e-4); return 48*jv(3,x)/x**3
def self_field(k,r0):       # one smeared atom: transverse self field (static part removed)
    x,w=np.polynomial.legendre.leggauss(60); U=np.concatenate([[0],np.geomspace(1,400/r0,120)]); s=0.
    for a,b in zip(U[:-1],U[1:]):
        u=(a+b)/2+(b-a)/2*x; Q2=u*u+k*k; s+=(b-a)/2*np.sum(w*(gh(np.sqrt(Q2)*r0)**2*(k*k-Q2/2)+0.5*u*u*gh(u*r0)**2))
    return s+2j/3*k**3
def plane_point(k,q,eta=2.2,N=6):   # sum over j != 0 of the retarded yy-field of point dipoles times e^{iqx}, Ewald
    n=np.arange(-N,N+1.); X,Y=np.meshgrid(n,n,indexing='ij'); m=(X!=0)|(Y!=0); X,Y=X[m],Y[m]; R=np.hypot(X,Y)
    Ap=np.exp(1j*k*R)*erfc(eta*R+1j*k/2/eta); W=Ap.real; E=np.exp(-(eta*R)**2+k*k/4/eta**2)
    W1=-k*Ap.imag-2*eta/np.pi**.5*E; W2=-k*k*W+4*eta**3*R/np.pi**.5*E
    S=W/R; S1=W1/R-W/R**2; S2=W2/R-2*W1/R**2+2*W/R**3
    sh=np.sum(np.exp(1j*q*X)*(k*k*S+S1/R+(Y/R)**2*(S2-S1/R)))
    GX,GY=np.meshgrid(2*np.pi*n+q,2*np.pi*n,indexing='ij'); s=np.sqrt(GX**2+GY**2-k*k+0j); s=np.where(np.hypot(GX,GY)<k,-1j*np.abs(s),s)
    lo=np.sum(2*np.pi/s*erfc(s/2/eta)*(k*k-GY**2))
    e0=np.exp(k*k/4/eta**2); W0=-1j*k*(1-erfc(1j*k/2/eta))-2*eta/np.pi**.5*e0; L0=1j*k-W0; lap=-k*k*L0-4*eta**3/np.pi**.5*e0
    return sh+lo-(k*k*L0+lap/3)
class Layer:
    def __init__(s,k,q,r0,shell=8):
        s.k,s.q,s.r0=k,q,r0; s.kap=np.sqrt(k*k-q*q)
        s.self=plane_point(k,q)+(r0**2/8)*4.5*5.090258+self_field(k,r0)+(gh(q*r0)**2-1)*2j*np.pi*k*k/s.kap     # full in-plane coupling (K0 + c0); last term: exact smearing of the radiating harmonic G = 0 (else energy is lost at oblique incidence and M = 10^6)
        n=[(i,j) for i in range(-3,4) for j in range(-3,4) if i*i+j*j<=shell]; n.sort(key=lambda t:t[0]**2+t[1]**2); n=np.array(n)*2*np.pi
        P2=(n[:,0]+q)**2+n[:,1]**2; s.s=np.sqrt(P2-k*k+0j); s.s[0]=-1j*s.kap; s.g=gh(np.sqrt(P2)*r0); s.C=2*np.pi*s.g*(k*k-n[:,1]**2)/s.s; s.P=np.exp(-s.s)
    def cell(s,ainv):
        D=ainv-s.self; r=np.outer(s.C,s.g)/D; return r,np.eye(len(s.g))+r
    def stack(s,ainv,j):   # 2^j layers, returns T relative to the free wave, reference planes = early/last layer
        r,t=s.cell(ainv); I=np.eye(len(s.g)); M=1
        for _ in range(j):
            Pr=s.P[:,None]*r; K=np.linalg.solve(I-Pr@Pr,s.P[:,None]*t); r,t=r+t@(Pr@K),t@K; M*=2
        return M,t[0,0],r[0,0]          # t00 contains e^{i kap (M-1)}
    def bloch(s,ainv):
        r,t=s.cell(ainv); n=len(s.g); I=np.eye(n); Z=0*I; P=np.diag(s.P)
        lam=eig(np.block([[P@t,Z],[-r,I]]),np.block([[I,-P@r@P],[Z,t@P]]),right=False); lam=lam[np.isfinite(lam)]
        a=np.angle(lam[np.abs(np.abs(lam)-1)<1e-7]); a=a[a>0]; return float(a[0]) if len(a) else np.nan
def FP(Q,kap,l):
    r=np.sin((Q-kap)/2)/np.sin((Q+kap)/2); e=np.exp(1j*Q*l); return e*(1-r*r)/(1-r*r*e*e),r
if __name__=='__main__':
    guard(); np.set_printoptions(precision=6)
    # static constant and check of the sums against the reciprocal sum (formula, own coding)
    for r0 in (0.1,0.05):
        L=Layer(1e-3,0.,r0); v=np.array([np.sum((L.C*L.g*np.exp(-L.s*d))[1:]).real for d in (1,2,3,4)])
        print('r0 %.2f  in-plane point sum %.5f (known 4.51681)  J0-4pi/3 = %.5f = %.3f r0^2'%(r0,plane_point(1e-3,0.).real,L.self.real+2*v.sum()-4*np.pi/3,(L.self.real+2*v.sum()-4*np.pi/3)/r0**2))
    print('imag check (energy): Im self - 2 pi k^2 gh^2/kap =',['%.1e'%(Layer(k,q,.05).self.imag-2*np.pi*k*k/np.sqrt(k*k-q*q)*float(gh(q*.05))**2) for k,q in ((.1,0),(.1,.06),(.01,.005))])
    print('  k     sin  n_LL  Q/k(eig) n_a-n_LL   |T| ||  error of (3.4)/k at M = 2^2, 2^6, 2^10, 2^14, 2^20 | bound/k | phase error with n_LL at M=2^20 | R+T-1')
    for k,sn,n,r0 in ((.1,0,1.33,.05),(.05,0,1.5,.05),(.01,0,1.5,.05),(.00377,0,1.5,.05),(.05,.7,1.5,.05),(.01,.7,1.5,.05),(.05,0,2.4,.1),(.01,0,2.4,.1),(.01,.9,3.0,.1)):
        q=k*sn; L=Layer(k,q,r0); ainv=4*np.pi/(n*n-1)+4*np.pi/3; Q=L.bloch(ainv); out=[]
        for j in (2,6,10,14,20):
            M,t,r=L.stack(ainv,j); T,rr=FP(Q,L.kap,M); out.append(abs(t*np.exp(1j*L.kap)-T)/k)
        beta=ainv-L.self.real; sg=np.sin((Q-L.kap)/2); eta=.1661/(beta-.4143-8*np.pi*k*k); B=4*sg*eta*(1+rr)/(1-rr-4*sg*eta)
        nLLz=np.sqrt(n*n*k*k-q*q)
        print('%.5f %.1f %.2f %.6f %+.2e %.4f || '%(k,sn,n,Q/k,np.hypot(Q,q)/k-n,abs(t)),' '.join('%.5f'%x for x in out),'| %.5f | %.1f rad | %.0e'%(B/k,(Q-nLLz)*M,abs(t)**2+abs(r)**2-1))
    print('RESULT ok, mem MB %.0f'%rss())
