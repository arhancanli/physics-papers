# What the winding number of the slab means measures: d=2, L=24, N=96, smooth fields with noise, vortex pairs, transverse winding; step (i) of Lemma 4.3.
import numpy as np
rng=np.random.default_rng(3); L,N=24,96; x=np.arange(N)[:,None]; y=np.arange(L)[None,:]; pr=lambda z: np.angle(np.exp(1j*z))
def avs(T,l):
    A=np.exp(1j*T).mean(1); c=np.concatenate([[0],np.cumsum(np.concatenate([A,A[:l]]))]); return (c[l:l+N]-c[:N])/l
def wind(a): return np.angle(np.roll(a,-1)/a).sum()/(2*np.pi)
def smooth(k,amp):
    f=sum(rng.normal()*np.cos(2*np.pi*(p*x/N+q*y/L)+rng.uniform(0,6)) for p in range(1,4) for q in (0,1)); return 2*np.pi*k*x/N+amp*f/abs(f).max()
bad=n=0; badl=nl=0; lines=0
for tr in range(1500):
    k=rng.integers(-5,6); T=smooth(k,rng.uniform(0,1.2))+rng.uniform(0,2.2)*rng.uniform(-1,1,(N,L)); a=avs(T,L//2); m=abs(a).min()
    if m<=4/L: continue
    n+=1; w=wind(a); bad+=abs(w-k)>1e-6
    lw=np.rint(pr(np.roll(T,-1,0)-T).sum(0)/(2*np.pi)); lines+=(lw!=k).any()
    if m>8/L:
        for l in range(L//2,N//2+1,3):
            b=[avs(T,j) for j in range(L//2,l+1)]
            if min(abs(z).min() for z in b)>8/L: nl+=1; badl+=abs(wind(b[-1])-w)>1e-6
print('smooth+noise: tested %d, w differs from the winding k of the smooth part: %d; fields in which some single line has another sum of principal differences: %d'%(n,bad,lines))
print('slab lengths: tested %d, failures %d'%(nl,badl))
z=(x+.5-48)+1j*(y+.5-6); z2=(x+.5-48)+1j*(y+.5-18)
def pair(h):   # vortex at row y0, antivortex at row y0+h, periodic by images
    T=0
    for i in range(-3,4):
        for j in range(-6,7): T=T+np.angle((x+.5-48+i*N)+1j*(y+.5-6+j*L))-np.angle((x+.5-48+i*N)+1j*(y+.5-6-h+j*L))
    return T
for h in (4,8,12,16,20):
    T=pair(h); a=avs(T,L//2); lw=np.rint(pr(np.roll(T,-1,0)-T).sum(0)/(2*np.pi)); print('vortex pair, distance %d: min|a|=%.3f (4/L=%.3f) w=%.0f, lines with sums'%(h,abs(a).min(),4/L,wind(a)),{int(p):int(q) for p,q in zip(*np.unique(lw,return_counts=True))})
T=2*np.pi*y/L+0*x; print('transverse winding: min|a|=%.1e (not in any Omega_k), energy above the minimum = %.1f J, barrier scale 2 pi^2 J = 19.7 J'%(abs(avs(T,L//2)).min(),N*L*(1-np.cos(2*np.pi/L))))

print('RESULT','PASS' if bad==0 and badl==0 and n>1200 and lines>0 else 'CHECK')
