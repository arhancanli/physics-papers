# Theorem 1 on one bond, floating point: exact free energies for N colours by group theory against min F. A: hopping only (J = 0); B: pair exchange only (t = 0). Uneven targets de_x, de_y.
# A: 2N flavours, each empty / one electron / full (pseudospin 1/2 for the place of the electron). B: 2N pair modes (x s, y -s): empty/full = quasispin 1/2, or single at x or y.
import numpy as np
from math import lgamma
from scipy.optimize import minimize
lb=lambda n,k:lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1) if 0<=k<=n else -np.inf
def lmult(p,twoj): k=(p-twoj)//2; return lb(p,k)+np.log((twoj+1)/(p-k+1))   # log of the multiplicity of spin twoj/2 in p spins 1/2
def lse(v): v=np.array(v); m=v.max(); return m+np.log(np.exp(v-m).sum())
def A(N,t,J,W,de,mu,T):
    acc={}; F=2*N; pot=lambda n,d:W/N*(n-(1-d)*N)**2-mu*n
    for D2 in range(F+1):
        for q in range(min(F-D2,2*N-2*D2)+1):
            lw=lgamma(F+1)-lgamma(D2+1)-lgamma(q+1)-lgamma(F-D2-q+1)
            for tj in range(q%2,q+1,2): acc.setdefault((2*D2+q,tj),[]).append(lw+lmult(q,tj))
    out=[]
    for (n,tj),v in acc.items():
        j=tj/2; m=np.arange(-j,j+1); nx=n/2+m; ny=n/2-m; ok=(nx<=N)&(ny<=N)&(nx>=0)&(ny>=0)
        if not ok.any(): continue
        M=m[ok]; nx=nx[ok]; ny=ny[ok]; H=np.diag(pot(nx,de[0])+pot(ny,de[1]))
        if len(M)>1: o=-t/N*np.sqrt((N-nx[:-1])*(N-ny[:-1]+1))*np.sqrt(np.clip(j*(j+1)-M[:-1]*(M[:-1]+1),0,None)); H+=np.diag(o,1)+np.diag(o,-1)
        out.append(lse(v)+lse(-np.linalg.eigvalsh(H)/T))
    return -T*lse(out)/N
def B(N,t,J,W,de,mu,T):
    F=2*N; out=[]; pot=lambda n,d:W/N*(n-(1-d)*N)**2-mu*n
    for kx in range(F+1):
        for ky in range(F-kx+1):
            q=F-kx-ky; lw=lgamma(F+1)-lgamma(kx+1)-lgamma(ky+1)-lgamma(q+1)
            for tj in range(q%2,q+1,2):
                j=tj/2; M=np.arange(-j,j+1); nx=kx+q/2+M; ny=ky+q/2+M; ok=(nx<=N)&(ny<=N)
                if ok.any(): out.append(lw+lmult(q,tj)+lse(-(pot(nx,de[0])+pot(ny,de[1])-J/(2*N)*(j*(j+1)-M*(M-1)))[ok]/T))
    return -T*lse(out)/N
def minF(t,J,W,de,mu,T,mean=lambda a,b:np.sqrt(a*b)):
    def Fb(v):
        lx,ly,h,D=v; e,U=np.linalg.eigh(np.array([[lx,h,0,D],[h,ly,D,0],[0,D,-lx,-h],[D,0,-h,-ly]])); f=1/(1+np.exp(np.clip(e/T,-500,500))); G=(U*f)@U.T; f=np.clip(f,1e-300,1)
        S=-(f*np.log(f)+(1-f)*np.log(np.clip(1-f,1e-300,1))).sum(); r=np.array([G[2,2]-G[0,0],G[3,3]-G[1,1]]); al=.5*(G[0,3]+G[1,2])
        return 10-r.min() if r.min()<0 else -4*t*mean(r[0],r[1])*G[0,1]-2*J*al*al+W*((r-np.array(de))**2).sum()-mu*(2-r.sum())-T*S
    rng=np.random.default_rng(0); return min(minimize(Fb,rng.normal(size=4),method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-15,maxiter=9000)).fun for _ in range(10))
ok=True
for name,fn,par,Ns,wrong in (('hopping',A,(1.,0.,3.,(.1,.55),.2,.2),(8,12,16,24,32,48),dict(mean=lambda a,b:(a+b)/2)),('pairs',B,(0.,2.,2.,(.1,.55),.2,.2),(8,12,16,24,32,48),None)):
    v=np.array([fn(N,*par) for N in Ns]); m=minF(*par); T=par[-1]; lg=np.array([-(T/2)*np.log(N)/N if fn is B else 0 for N in Ns]); X=np.array([[1,1/N,1/N**2,1/N**3] for N in Ns]); c=np.linalg.lstsq(X[1:],(v-lg)[1:],rcond=None)[0][0]
    print(f'{name}: min F = {m:.6f}; N (F_N/N - min F) for N =',Ns,':',np.round((v-m)*np.array(Ns),4)); print(f'   extrapolated to N = infinity {c:.6f}, difference from min F {c-m:+.1e}'); ok&=abs(c-m)<3e-5
    if wrong: b=minF(*par,**wrong); print(f'CONTROL (arithmetic mean of the hole densities instead of the geometric one, {b:.6f}):','refused' if abs(b-c)>1e-3 else 'ACCEPTED')
    else: b=minF(0.,1e-9,*par[2:]); print(f'CONTROL (no pairs in the limit functional, {b:.6f}):','refused' if abs(b-c)>1e-3 else 'ACCEPTED')
    ok&=abs(b-c)>1e-3
print('RESULT ok' if ok else 'RESULT FAIL')
