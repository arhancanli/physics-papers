"""How the trial lattices were found: minimisation of the energy over the Fourier coefficients in floating point.  No part of the proof.
usage: python3 search_trials.py H [SHELLS]"""
import json,sys,numpy as np
from scipy.optimize import minimize
from scipy.fft import fft2,ifft2
def setup(n,kind='hex'):
    a1=np.array([1.,0]); a2=np.array([.5,3**.5/2]) if kind=='hex' else np.array([0,1.])
    A=np.array([a1,a2]).T; Bi=np.linalg.inv(A)   # u = Bi x
    k=np.fft.fftfreq(n,1/n); k[n//2]=0
    K1,K2=np.meshgrid(k,k,indexing='ij')
    # d/dx_j = sum_i Bi[i,j] d/du_i
    kx=2*np.pi*(Bi[0,0]*K1+Bi[1,0]*K2); ky=2*np.pi*(Bi[0,1]*K1+Bi[1,1]*K2)
    u=(np.arange(n)/n); U,V=np.meshgrid(u,u,indexing='ij')
    return A,kx,ky,U,V
def parts(m,kx,ky):
    M=fft2(m,axes=(1,2)); 
    k2=kx**2+ky**2
    dm=lambda K:ifft2(1j*K*M,axes=(1,2)).real
    d1,d2=dm(kx),dm(ky)
    ex=.5*np.mean((d1**2+d2**2).sum(0)); 
    curl=np.stack([d2[2],-d1[2],d1[1]-d2[0]])
    dmi=np.mean((m*curl).sum(0)); z=np.mean(1-m[2])
    lap=ifft2(-k2*M,axes=(1,2)).real
    return ex,dmi,z,-lap,2*curl
def init(kind,n,R=.5):
    A,kx,ky,U,V=setup(n,kind); best=None
    for i in (-1,0,1):
        for j in (-1,0,1):
            X=np.einsum('ij,jkl->ikl',A,np.stack([U-.5+i,V-.5+j])); r=np.hypot(*X)
            if best is None: br=r.copy();bx=X.copy();best=1
            else:
                s=r<br; br[s]=r[s]; bx[:,s]=X[:,s]
    t=np.pi*np.clip(1-br/R,0,1); r=np.where(br>0,br,1)
    return np.stack([-np.sin(t)*bx[1]/r,np.sin(t)*bx[0]/r,np.cos(t)]),A,kx,ky
def shells(ns):
    d={}
    for i in range(-9,10):
        for j in range(-9,10):
            q=i*i+j*j-i*j
            if q>0: d.setdefault(q,[]).append((i,j))
    return [(q,sorted(d[q])) for q in sorted(d)[:ns]]
def basis(sh,U,V):
    n=U.shape[0]; Z=[np.ones((n,n))]; P=[]
    for q,ks in sh:
        Z.append(sum(np.cos(2*np.pi*(i*U+j*V)) for i,j in ks))
        P.append(np.stack([-sum((2*j-i)/3**.5*np.sin(2*np.pi*(i*U+j*V)) for i,j in ks), sum(i*np.sin(2*np.pi*(i*U+j*V)) for i,j in ks)]))
    return np.array(Z),np.array(P)
def energy(x,h,Z,P,kx,ky,grad=True):
    ns=len(P); n=Z.shape[1]
    N=np.empty((3,n,n)); N[2]=np.tensordot(x[:ns+1],Z,1); N[:2]=np.tensordot(x[ns+1:],P,1)
    nr=np.sqrt((N**2).sum(0)); m=N/nr; ex,d,z,g1,g2=parts(m,kx,ky); k=-d/(2*ex); e=ex*k*k+d*k+h*z
    g=(k*k*g1+k*g2)/n**2; g[2]-=h/n**2; g=(g-m*(g*m).sum(0))/nr
    return e,np.concatenate([np.tensordot(Z,g[2],2),np.tensordot(P,g[:2],3)]),(ex,-d,z,1/k,nr.min())
def fit(h,ns,n=40,m0=None,x0=None,mu=0.):
    A,kx,ky,U,V=setup(n); sh=shells(ns); Z,P=basis(sh,U,V)
    if x0 is None:
        m,_,_,_=init('hex',n); m=np.roll(m,(n//2,n//2),axis=(1,2)); M=np.concatenate([Z.reshape(ns+1,-1)]).T
        c=np.linalg.lstsq(M,m[2].ravel(),rcond=None)[0]; d=np.linalg.lstsq(P.reshape(ns,-1).T,m[:2].ravel(),rcond=None)[0]; x0=np.concatenate([c,d])
    w=np.array([0.]+[q*q for q,_ in sh]*1+[q**2*q for q,_ in sh],float)   # mild smoothing penalty: keeps the analytic strip wide
    def obj(x):
        o=energy(x,h,Z,P,kx,ky); s=x@x; p=(w*x)@x/s; return 100*(o[0]+mu*p),100*(o[1]+mu*(2*w*x-2*p*x)/s)
    r=minimize(obj,x0,jac=True,method='L-BFGS-B',options=dict(maxiter=1500,maxfun=2500,ftol=1e-14,gtol=1e-9))
    x=r.x/np.abs(r.x[0]) if abs(r.x[0])>.2 else r.x
    return x,energy(x,h,Z,P,kx,ky)
if __name__=="__main__":
    h=float(sys.argv[1]); ns=int(sys.argv[2]) if len(sys.argv)>2 else 12; x,(e,_,q)=fit(h,ns); xi=[int(round(v*1e7)) for v in x]
    print(json.dumps(dict(h=sys.argv[1],shells=ns,c=xi[:ns+1],d=xi[ns+1:]))); print('energy %.6f, A=%.4f B=%.4f C=%.5f, period %.3f, smallest |N| on the grid %.3f'%((e,)+tuple(q)))
