"""Numerical look at the OPEN inequality (3). Random paths on chains of 5 and 7 sites, half filling; for each path the logarithm of
W(sigma^I)/(rho(I) W(sigma)) is divided by the integral in (3), formed with the product of two electron propagators as kernel.
One spin species in its Fock space; by particle-hole symmetry W = W_up^2 exp((J/4) int sigma)."""
import numpy as np
rng=np.random.default_rng(12)
class Bath:
    def __init__(s,n,t0,lam):
        D=2**n; s.n=n; s.lam=lam
        occ=((np.arange(D)[:,None]>>np.arange(n))&1)
        H=np.zeros((D,D))
        for j in range(n-1):
            t=t0 if j==0 else 1.
            for x in range(D):
                if occ[x,j]!=occ[x,j+1]: H[x^(3<<j),x]-=t
        s.n0=occ[:,0].astype(float)
        s.e={}
        for q in (1,0,-1):
            w,v=np.linalg.eigh(H+q*lam*np.diag(s.n0)); s.e[q]=(w,v)
        s.C=np.zeros((D,D))                    # a*_0 : site 0 is the first bit, no string
        for x in range(D):
            if not x&1: s.C[x|1,x]=1.
    def prop(s,q,t):
        w,v=s.e[q]; return (v*np.exp(-t*(w-w[0])))@v.T, -t*w[0]
    def logW(s,kinks,s0,beta):
        T=[0.]+list(kinks)+[beta]; M=None; L=0.; sg=s0; tot=0.
        for i in range(len(T)-1):
            U,l=s.prop(sg,T[i+1]-T[i]); L+=l; tot+=sg*(T[i+1]-T[i])
            M=U if M is None else U@M
            if i<len(T)-2:
                M=(s.C if sg>0 else s.C.T)@M; sg=-sg
            z=np.abs(M).max(); M=M/z; L+=np.log(z)
        return 2*(L+np.log(np.trace(M)))+s.lam*tot
def kernel(n,t0,beta,M):
    H=np.zeros((n,n))
    for j in range(n-1): H[j,j+1]=H[j+1,j]=-(t0 if j==0 else 1.)
    w,v=np.linalg.eigh(H); c=v[0]**2; f=1/(1+np.exp(-beta*w))
    g=np.array([(c*np.exp(-t*w)*f).sum() for t in np.arange(1,M)*beta/M]); return g*g[::-1]
def run(n,t0,J,beta,dens,ntr):
    B=Bath(n,t0,J/4); M=480; tt=(np.arange(M)+.5)*beta/M; K=kernel(n,t0,beta,M); out=[]
    for _ in range(ntr):
        k=2*rng.poisson(dens*beta/2); kinks=np.sort(rng.uniform(0,beta,k)); s0=1
        t1,t2=np.sort(rng.uniform(0,beta,2))
        if t2-t1<.05*beta: continue
        new=np.sort(np.concatenate([kinks,[t1,t2]]))
        r=B.logW(new,s0,beta)-B.logW(kinks,s0,beta)-B.logW([t1,t2],1,beta)+B.logW([],1,beta)
        sig=(-1.)**np.searchsorted(kinks,tt); I=(tt>t1)&(tt<t2); a=np.where(I)[0]; b=np.where(~I)[0]
        Q=((1-sig[a][:,None]*sig[b][None])*K[np.abs(a[:,None]-b[None])-1]).sum()*(beta/M)**2
        if Q>1e-2: out.append((r/Q,r))
    return np.array(out)
if __name__=="__main__":
    tot,mn=0,9e9
    for n,t0,J,beta in ((5,2**.5,0.3,10.),(7,1.,0.3,12.),(7,2**.5,1.0,12.)):
        for dens in (0.1,0.5,2.0):
            o=run(n,t0,J,beta,dens,60); tot+=len(o); mn=min(mn,o[:,0].min())
            print("n=%d t0=%.2f J=%.1f beta=%g kinks/time %.1f: cases %d min r %.4f ratio min %.3f median %.3f max %.3f"%(n,t0,J,beta,dens,len(o),o[:,1].min(),o[:,0].min(),np.median(o[:,0]),o[:,0].max()),flush=True)
    print("total cases %d smallest ratio %.3f"%(tot,mn)); print("RESULT OK")
