# Set one (floating point): equal sides, d = 3. (1) W_1 <= D for blocks of unequal sides, with a larger matrix as control. (2) The algebra of Lemma 8.2 for random
# block means and random time averages. (3) The gradient of y and the twist (Appendix) for random fields. About 130 MB.
import numpy as np, resource, math
rng=np.random.default_rng(5); bad=0
def cuts(L,n): e=np.linspace(0,L,n+1).round().astype(int); return e
def lapinv(f,L):
    c=2-2*np.cos(2*np.pi*np.arange(L)/L); e=c[:,None,None]+c[None,:,None]+c[None,None,:]; e[0,0,0]=1; F=np.fft.fftn(f)/e; F[0,0,0]=0; return np.fft.ifftn(F).real
top=[]
for L,n in ((10,3),(14,4),(22,5),(24,4)):
    e=cuts(L,n); b=L//n; ind=[np.arange(e[i],e[i+1]) for i in range(n)]; m={}
    for B in np.ndindex(n,n,n): f=np.zeros((L,)*3); f[np.ix_(*[ind[i] for i in B])]=1; m[B]=f/f.sum()
    A=np.array([m[B].ravel() for B in np.ndindex(n,n,n)]); DA=np.array([lapinv(m[B],L).ravel() for B in np.ndindex(n,n,n)]); Gm=A@DA.T    # <m_B, D^-1 m_B'> on mean zero parts
    idx={B:i for i,B in enumerate(np.ndindex(n,n,n))}; P=[]
    for B in np.ndindex(n,n,n):
        for a in range(3): C=list(B); C[a]=(C[a]+1)%n; v=np.zeros(n**3); v[idx[B]]+=1; v[idx[tuple(C)]]-=1; P.append(v)
    P=np.array(P); top.append(b*b/(b+1)*np.linalg.eigvalsh(P@Gm@P.T)[-1])
ok=max(top)<=1+1e-9; bad+=not ok; print('pass' if ok else 'FAIL','(1) largest eigenvalue of D^-1/2 W_1 D^-1/2:',' '.join('%.4f'%x for x in top))
c=max(top)*2; print('control refused' if c>1 else 'FAIL control accepted','(1) with 2 W_1: %.4f'%c); bad+=c<=1
worst=9.; br=9.
for _ in range(4000):
    s=rng.uniform(.1,1); h=s*s/16*rng.uniform(.05,1); D=rng.uniform(0,1-s); n=int(rng.integers(2,6)); b=int(math.ceil(1/h))+int(rng.integers(0,50)); g=h**4/8; ee=h/(5*n**1.5)
    br=min(br,(((D+1.5*h)/(1+h/3)-D/(1-h/3))/2)/h)
    a=rng.normal(size=(n,)*3)+1j*rng.normal(size=(n,)*3); a=rng.uniform(0,1)*a/abs(a).max(); a=a*rng.uniform(0,1)+rng.uniform(0,1)*(1-abs(a).max()); dl=ee*np.exp(2j*np.pi*rng.random((n,)*3)); A=a+dl
    grad=lambda x: sum((abs(x-np.roll(x,1,i))**2).sum() for i in range(3)); am=s-2*h; S=(abs(a)**2<am).sum(); Y=grad(a)+g*(np.maximum(am-abs(a)**2,0)**2).sum()
    gain=h*(h/3)**2*4*b**3/(b+1)**2*.4*h*S*2/b; worst=min(worst,((1-h)**2*b/(b+1)*grad(A)+gain-(1-5*h)*(Y-h))/h)
ok=worst>=0 and br>=.4; bad+=not ok; print('pass' if ok else 'FAIL','(2) smallest slack of the exponent/h %.4f ; smallest bracket/h %.4f (used: 0.40)'%(worst,br))
r1=r2=0; wind=0
def wv(a,i): return np.angle(np.roll(a,-1,i)/a).sum(i)/(2*np.pi)
for L,n in ((40,4),(60,5)):
    e=cuts(L,n); b=L//n; x=np.arange(L); X=np.meshgrid(x,x,x,indexing='ij'); siz=np.diff(e).astype(float); vol=siz[:,None,None]*siz[None,:,None]*siz[None,None,:]
    mean=lambda u: np.add.reduceat(np.add.reduceat(np.add.reduceat(u,e[:-1],0),e[:-1],1),e[:-1],2)/vol
    for tr in range(12):
        k0=rng.integers(-1,2,3)*(tr%2); th=2*np.pi*sum(int(k0[i])*X[i] for i in range(3))/L+rng.uniform(0,2.2)*rng.normal(size=(L,)*3); a=mean(np.exp(1j*th)); s=rng.uniform(.3,1); h=s*s/16; g=h**4/8; am=s-2*h
        nb=[np.roll(a,z,i) for i in range(3) for z in (1,-1)]; Yf=lambda a: sum((abs(a-np.roll(a,1,i))**2).sum() for i in range(3))+g*(np.maximum(am-abs(a)**2,0)**2).sum()
        GB=2*sum(a-q for q in nb)-4*g*np.maximum(am-abs(a)**2,0)*a; rep=lambda z: np.repeat(np.repeat(np.repeat(z,np.diff(e),0),np.diff(e),1),np.diff(e),2)
        dY=(np.conj(rep(GB/vol))*1j*np.exp(1j*th)).real; r1=max(r1,(dY**2).sum()/(4*Yf(a))/(24/b**3))
        k=rng.integers(-1,2,3); a2=mean(np.exp(1j*(th+2*np.pi*sum(int(k[i])*X[i] for i in range(3))/L)))
        if k.any(): r2=max(r2,abs(math.sqrt(Yf(a2))-math.sqrt(Yf(a)))/(38*math.sqrt((k**2).sum())*math.sqrt(n)))
        if tr%2==0 and abs(a).min()>.3:
            w=[wv(a2,i)-wv(a,i) for i in range(3)]; good=all(abs(w[i]-k[i]).max()<1e-9 for i in range(3)); wind+=1; bad+=not good
ok=r1<=1 and r2<=1 and wind>3; bad+=not ok; print('pass' if ok else 'FAIL','(3) |grad y|^2/(24/b^3) at most %.3f ; change of y under a twist/(38|k|n^(1/2)) at most %.3f ; winding vectors shifted by k in %d fields'%(r1,r2,wind))
print('RESULT','PASS' if not bad else 'FAIL','MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
