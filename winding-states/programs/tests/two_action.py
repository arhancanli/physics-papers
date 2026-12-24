# An attempt to refute the theorem in d=2 for small U. For U->0 the amplitude at a point is exp(-Agmon distance/sqrt U). Any explicit path from theta=0 to a point with
# one slab average = 0 gives an UPPER bound for the distance. The theorem needs distance >= every exponent it claims. A path below it would refute Lemma 4.1 or 5.1.
import numpy as np, scipy.optimize as so
from math import pi,sin,sqrt
rng=np.random.default_rng(5)
def run(L,N,K,starts):
    l=L//2; s=np.zeros((N,L),bool); s[:l]=True; nb=s.sum()
    def pot(T):
        e=0; g=np.zeros_like(T)
        for ax in (1,2):
            D=np.roll(T,-1,ax)-T; e=e+(1-np.cos(D)).sum((1,2)); S=np.sin(D); g+=np.roll(S,1,ax)-S
        return e,g
    def f(z,w):
        T=np.concatenate([np.zeros((1,N,L)),z.reshape(K,N,L)]); v,gv=pot(T); q=np.sqrt(v+1e-9); D=T[1:]-T[:-1]; r=np.sqrt((D**2).sum((1,2))+1e-12)
        c=(q[1:]+q[:-1])/2; S=sqrt(2)*(c*r).sum(); G=np.zeros_like(T)
        G[1:]+=(c/r)[:,None,None]*D; G[:-1]-=(c/r)[:,None,None]*D
        h=np.zeros(K+1); h[1:]+=r/2; h[:-1]+=r/2; G+=(h/(2*q))[:,None,None]*gv; G*=sqrt(2)
        a=np.exp(1j*T[-1][s]).sum()/nb; S+=w*abs(a)**2; ga=np.zeros((N,L)); ga[s]=2*w*(np.conj(a)*1j*np.exp(1j*T[-1][s])).real/nb; G[-1]+=ga
        return S,G[1:].ravel()
    x=(np.arange(N)+.5); out=[]
    y=np.arange(L)
    for st in starts:
        if st=='ramp': e=np.where(x<l,2*pi*x/l-pi,np.where(x<N/2+l/2,pi*(1-(x-l)/((N-l)/2)),-pi*(x-l-(N-l)/2)/((N-l)/2)))[:,None]*np.ones(L)
        if st=='step': e=(1.6*np.tanh(np.clip(x,0,l)-l/2)*np.where(x<l,1,np.clip(1-(x-l)/((N-l)/2),-1,1)))[:,None]*np.ones(L)
        if st=='trans': e=2.4*np.cos(2*pi*(y+.5)/L)[None,:]*np.where(x<l,1,np.clip(1-np.minimum(x-l,N-x)/l*1.,0,1))[:,None]
        if st=='blob': e=pi*np.exp(-(((x-l/2)**2)[:,None]+((y-L/2)**2)[None,:])/(L/3)**2)
        z=(np.arange(1,K+1)/K)[:,None,None]*e+.05*rng.normal(size=(K,N,L))
        z=z.ravel()
        for w in (50*L,1000*L,20000*L): R=so.minimize(f,z,args=(w,),jac=True,method='L-BFGS-B',options=dict(maxiter=700,maxcor=8)); z=R.x
        S,_=f(z,0.); T=z.reshape(K,N,L); a=abs(np.exp(1j*T[-1][s]).sum()/nb); out.append((S,a,st,pot(T)[0].max()))
    low=L**2*sin(pi/L)*pi/4       # integral of sqrt(2 J Gam (1-a^2)/2 |B|) da: what Lemma 1 allows at U->0
    claim=max(L**2*sin(pi/L)*sqrt((1-b*b)/8)*b for b in np.linspace(0,1,1001))
    b=min(o for o in out if o[1]<.02)
    print('L=%d N=%d'%(L,N),'paths:',' '.join('%s %.2f(|a|=%.3f,top %.1f)'%(o[2],o[0],o[1],o[3]) for o in out),'| needed %.2f, exponent of Theorem 2.2 at best %.2f | smallest path/needed %.2f'%(low,claim,b[0]/low),flush=True)
    return b[0]>=low*.98
ok=all([run(6,12,14,('ramp','step','trans','blob')),run(8,16,14,('ramp','step','trans','blob'))])
print('RESULT','PASS (no path refutes it)' if ok else 'CHECK')
