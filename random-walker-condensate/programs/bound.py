"""Test of the theorem: nu >= 1 - B - sqrt(B(B-1+x)) on even tori, for random positive definite functions, for two
states without condensate, and for Monte Carlo data. Everything in double precision; nothing here is used in a proof."""
import numpy as np, resource, os, sys
rng=np.random.default_rng(7); DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data'); bad=0
ft=lambda a: np.real(np.fft.fftn(a))/a.size
mean_nb=lambda G: sum(np.roll(G,t,i) for i in range(3) for t in (1,-1))/6
def torus(L):
    """c(k), parity, h_L = weights of the theorem (even sites, >= 0), h0 = the same without the added constant"""
    k=2*np.pi*np.arange(L)/L; g=np.meshgrid(*[np.cos(k)]*3,indexing='ij'); c=sum(g)/3; r=np.arange(L); even=sum(np.meshgrid(r,r,r,indexing='ij'))%2==0
    sp=np.zeros_like(even); sp[0,0,0]=sp[L//2,L//2,L//2]=True; f=np.where(sp,0,1/np.where(sp,1,1-c*c)); h0=ft(f); off=even.copy(); off[0,0,0]=False
    Lam=max(1,-L**3/2*h0[off].min()); return c,even,off,np.where(even,h0+2*Lam/L**3,0),np.where(even,h0,0),Lam
def lower(B,x): return 1-B-np.sqrt(np.maximum(B*(B-1+x),0))
def evaluate(G,h,off):                       # G(0)=1: x, B, bound
    loss=G-mean_nb(G); B=h[0,0,0]*loss[0,0,0]+(h*np.maximum(loss,0))[off].sum(); return 1-loss[0,0,0],B,loss
def report(name,ok):
    global bad; bad+=not ok; print(("ok    " if ok else "WRONG ")+name)
if __name__=="__main__":
    print("A. weights of the torus: W_L = h_L(0), threshold s_L = sqrt(1-1/W_L); infinite lattice: W = 1.516386, p = .340537, sqrt p = .583556")
    for L in (4,6,8,12,16,24,32,64):
        h,Lam=torus(L)[3::2]; W=h[0,0,0]; print(f"   L {L:3d}  W_L {W:.5f}  s_L {np.sqrt(1-1/W):.5f}  2Lam/V {2*Lam/L**3:.5f}")
    print("B. random positive definite functions, with and without mass at k = 0 and at (pi,pi,pi)")
    for L in (4,6,8):
        c,even,off,h,h0,Lam=torus(L); V=L**3; w=dict(theorem=9,far_sites_ignored=9,no_constant=9,odd_sites=9); n=0
        for t in range(2500):
            a=rng.random(c.shape)**rng.integers(1,12)*np.exp(-rng.uniform(0,6)*rng.choice([1,5,40])*np.abs(c-rng.uniform(-.2,1))**rng.integers(1,3)); a=a+np.flip(np.roll(a,-1,(0,1,2)),(0,1,2))
            a[0,0,0]=rng.choice([0,0,rng.random()*V*.2,rng.random()*a.sum()]); a[(L//2,)*3]=rng.choice([0,0,rng.random()*a.sum()*.1,a.sum()*.5]); a/=a.sum()
            G=ft(a)*V; x,B,loss=evaluate(G,h,off); nu=a[0,0,0]; n+=lower(B,x)>0; w['theorem']=min(w['theorem'],nu-lower(B,x))
            w['far_sites_ignored']=min(w['far_sites_ignored'],nu-lower(h[0,0,0]*(1-x),x)); B0=max(1-x,h0[0,0,0]*(1-x)+(h0*np.maximum(loss,0))[off].sum()); w['no_constant']=min(w['no_constant'],nu-lower(B0,x))
        report(f"L {L}: 2500 functions, smallest (condensate - bound) {w['theorem']:+.1e}; the bound is positive for {n}",w['theorem']>-1e-12)
        report(f"   controls that must fail: far sites ignored {w['far_sites_ignored']:+.2f}, torus constant left out {w['no_constant']:+.2f}",w['far_sites_ignored']<-.01 and w['no_constant']<-.01)
    print("C. state without condensate and without loss at the even sites: a_k = const/(1-c) for c > 0, half of it for c = 0, nothing for c < 0")
    for L in (16,32,64):
        c,even,off,h,h0,Lam=torus(L); q=c<1-1e-12; a=np.where(q,np.where(c>1e-9,1.,np.where(c<-1e-9,0,.5))/np.where(q,1-c,1),0); G=ft(a); G/=G[0,0,0]; x,B,loss=evaluate(G,h,off); s=np.sqrt(1-1/h[0,0,0])
        report(f"L {L}: x {x:.5f} below s_L {s:.5f}, bound {lower(B,x):+.4f} <= 0; largest loss at even r != 0: {loss[off].max():.1e}",lower(B,x)<=0)
        if L==32: report("   control: a threshold of .53 at L = 32 would be refuted by this state",x>.53)
    L=96; k=2*np.pi*(np.arange(L)+.5)/L; g=np.meshgrid(*[np.cos(k)]*3,indexing='ij'); c=sum(g)/3; K=np.where(c<0,1/(1-c),0).mean(); print(f"   limit of x for L -> infinity: 1-1/(2(W-K)) = {1-1/(2*(1.5163860591-K)):.4f}, K = {K:.5f}")
    w=np.real(np.fft.fftn(1/(1-np.abs(c)))*np.prod(np.meshgrid(*[np.exp(-1j*np.pi*np.arange(L)/L)]*3,indexing='ij'),axis=0))/L**3
    r=np.stack(np.meshgrid(*[np.arange(17)]*3,indexing='ij')); ev=(r.sum(0)%2==0)&(r.sum(0)>0); rr=np.sqrt((r**2).sum(0)); print(f"   Fourier coefficients of 1/(1-|c|) at the {ev.sum()} even sites with 0 <= r_i <= 16: smallest {w[:17,:17,:17][ev].min():+.4f}, smallest |r| x coefficient {(rr*w[:17,:17,:17])[ev].min():+.3f}")
    print("D. a condensed state cut into cubes of side l, mean over all positions (torus of side 48): no condensate, loss at far even sites")
    c,even,off,h,h0,Lam=torus(48); r=np.minimum(np.arange(48),48-np.arange(48))
    for l in (8,12,16,24):
        t=np.maximum(0,1-r/l); G=.6*t[:,None,None]*t[None,:,None]*t[None,None,:]; G[0,0,0]=1; x,B,loss=evaluate(G,h,off); nu=G.mean(); far=off&(r[:,None,None]+r[None,:,None]+r[None,None,:]>2)
        report(f"l {l:2d}: x {x:.4f}, condensate {nu:.4f}, B(1+x) {B*(1+x):.4f} (without the far losses {h[0,0,0]*(1-x)*(1+x):.4f}), bound {lower(B,x):+.4f}; largest single loss with |r|_1 > 2: {loss[far].max():.4f}",nu>=lower(B,x))
    print("E. Monte Carlo data (folder data): cubic means, 24 batches, errors by leaving one batch out")
    for f in ("V0.txt","V0b.txt","V0c.txt","V2t.txt","half.txt"):
        p=os.path.join(DATA,f); head=open(p).readline().strip(); d=np.loadtxt(p); L=int(round(len(d)**(1/3))); idx=d[:,:3].astype(int); T=np.zeros((d.shape[1]-3,L,L,L)); T[:,idx[:,0],idx[:,1],idx[:,2]]=d[:,3:].T
        M=np.minimum(np.arange(L),L-np.arange(L)); key=np.sort(np.stack(np.meshgrid(M,M,M,indexing='ij')),0); cl=key[0]*10000+key[1]*100+key[2]
        u,inv,cnt=np.unique(cl.ravel(),return_inverse=True,return_counts=True); inv=inv.ravel(); S=np.array([(np.bincount(inv,t.ravel())/cnt)[inv].reshape(L,L,L) for t in T]); c,even,off,h,h0,Lam=torus(L)
        def obs(G):
            rho=G[0,0,0]; x,B,loss=evaluate(G/rho,h,off); return np.array([rho,x,G.mean()/rho,B,lower(B,x),h[0,0,0]*(1-x)]+[loss[t]*1 for t in ((1,0,0),(1,1,0),(2,0,0),(2,1,1),(2,2,0),(3,3,4),(4,4,4))])
        m=obs(S.mean(0)); n=len(S); J=np.array([obs(np.delete(S,i,0).mean(0)) for i in range(n)]); e=np.sqrt((n-1)/n*((J-J.mean(0))**2).sum(0)); q=lambda i:f"{m[i]:.4f}({e[i]*1e4:.0f})"
        print("  ",f,head); print(f"     density {q(0)}, x {q(1)}, condensate fraction {q(2)}; B {q(3)} (of it from the start site {q(5)}), bound of the theorem {q(4)}, 1/(1+x) = {1/(1+m[1]):.4f}")
        print("     loss/density at (100) "+q(6)+", (110) "+q(7)+", (200) "+q(8)+", (211) "+q(9)+", (220) "+q(10)+", (334) "+q(11)+", (444) "+q(12)); report("bound below the measured condensate fraction",m[4]<=m[2])
    print("peak MB %.0f; %s"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,"ALL OK" if not bad else f"{bad} WRONG")); sys.exit(int(bad>0))
