# Equal sides, second set: the pass between winding 0 and winding 1 for the classical functional Y on (Z/n)^2, by a string of 25 fields that is moved downhill.
# Order parameter 1 (a_1 = 1), weight g of the amplitude. Two starting paths: amplitude through zero everywhere, and a vortex pair drawn apart. The energy is also evaluated between the fields, so each height is an upper bound for the pass (floating point).
# Controls: with g = 0.1 the pass at n = 16 lies below 4 pi ln n; with g = 0.001 the state of winding 1 does not exist. So the logarithm needs large n if g is small.
import numpy as np, resource
from math import log,pi,sqrt
def height(n,g):
    P=25; ones=1.0
    X,Yc=np.meshgrid(np.arange(n),np.arange(n),indexing='ij')
    def en(a): return (abs(a-np.roll(a,1,-2))**2).sum((-1,-2))+(abs(a-np.roll(a,1,-1))**2).sum((-1,-2))+g*(np.clip(ones-abs(a)**2,0,None)**2).sum((-1,-2))
    def gr(a): return 2*(4*a-np.roll(a,1,-1)-np.roll(a,-1,-1)-np.roll(a,1,-2)-np.roll(a,-1,-2))-4*g*np.clip(ones-abs(a)**2,0,None)*a
    def share(a):
        q=np.roll(a,-1,0); ang=np.angle(q*np.conj(a)); good=((abs(a)>.3)&(abs(q)>.3)&(abs(ang)<2)).all(0); w=np.rint(ang.sum(0)/2/pi).astype(int)[good]
        return (np.unique(w,return_counts=True)[1].max() if len(w) else 0)/n
    tw=np.exp(2j*pi*X/n)
    def relax(path,steps):
        dt=.055
        for it in range(steps):
            path[1:-1]-=dt*gr(path[1:-1])
            if it%5==4:
                l=np.sqrt((abs(np.diff(path,axis=0))**2).sum((1,2))); s=np.concatenate([[0],np.cumsum(l)]); t=np.linspace(0,s[-1],P); j=np.clip(np.searchsorted(s,t)-1,0,P-2)
                w=((t-s[j])/(s[j+1]-s[j]+1e-300))[:,None,None]; path=path[j]*(1-w)+path[j+1]*w
        return path
    fine=lambda q: max(en(q[:-1]*(1-c)+q[1:]*c).max() for c in np.linspace(0,1,9)) if len(q)>1 else en(q).max()
    a0=np.ones((n,n),complex); rng=np.random.default_rng(3); res=[]
    lam_=np.linspace(0,1,P)[:,None,None]
    starts={}
    starts['wall']=(1-lam_)*a0+lam_*tw*np.exp(1j*rng.uniform(0,6))                    # amplitude through zero everywhere
    # pair drawn apart: interpolate rows from winding 0 to winding 1 one after the other
    prof=np.clip((np.linspace(-.1,1.1,P)[:,None]*n-np.arange(n)[None])/2,0,1)
    starts['pair']=np.array([-(1-p)[None]*np.ones((n,n))+p[None]*np.exp(1j*(2*pi*X/n-pi)) for p in prof])
    for name,p in starts.items():
        p=p.astype(complex)+.02*(rng.normal(size=p.shape)+1j*rng.normal(size=p.shape))
        for end in (0,-1):
            z=p[end]
            for _ in range(20*n): z=z-.055*gr(z)
            p[end]=z
        p=relax(p,40*n+1500); z=p[-1]; i=min(max(int(en(p).argmax()),3),P-4); tp=np.linspace(0,6,P); j=np.minimum(tp.astype(int),5); c=(tp-j)[:,None,None]; top=relax(p[i-3+j]*(1-c)+p[i-2+j]*c,1500)
        E=max(fine(p[:i-2]),fine(top),fine(p[i+3:]))   # the string again, finer, around its highest field
        W=np.rint(np.angle(np.roll(z,-1,0)*np.conj(z)).sum(0)/2/pi)
        if (W==1).all() and abs(z).min()>.3: res.append(E)
    return res
ok=True; prev=None
for n in (16,24,32,48,64):
    r=height(n,1.); m=min(r); ok&=len(r)==2 and max(r)-m<.2 and m>4*pi*log(n); print('SADDLE n=%d heights %s  minus 4 pi ln n: %.2f'%(n,' '.join('%.2f'%x for x in r),m-4*pi*log(n)),flush=True); d=None if prev is None else m-4*pi*log(n)-prev; prev=m-4*pi*log(n)
ok&=0<=d<.2
r=height(16,.1); s=height(16,.001); print('CONTROL g=0.1 n=16: height %.2f, 4 pi ln n = %.2f'%(min(r),4*pi*log(16))); print('CONTROL g=0.001 n=16: paths that end in a state of winding 1: %d'%len(s))
ok&=min(r)<4*pi*log(16) and not s
print('RESULT','PASS' if ok else 'CHECK','memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
