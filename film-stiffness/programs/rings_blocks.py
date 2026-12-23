"""Classical rotors, K = J/T: blocks with fixed boundary angles (Lemmas 5.1(c), 5.3) and rings (Lemma 5.4).
Blocks: exact sums over angles on a grid (the error is exponentially small in the number of grid points). Rings: Monte Carlo, heat bath + reflections."""
import numpy as np, math, sys, resource
bad=0; count=0
def chk(name,l,r,tol=1e-6):
    global bad,count
    count+=1
    if not l<=r+tol*(1+abs(r)): bad+=1; print("VIOLATION",name,l,r)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3)
    if m>560: print("MEMORY STOP"); sys.exit(3)
    return m
GRID={2:32,3:32,4:26,5:22,6:18}
def logZ_block(l,f,K):
    """-log of the partition function up to a constant; interior sites (i,j), 1<=i,j<=l-1, boundary angles f(i,j)"""
    N=GRID[l]; x=2*math.pi*np.arange(N)/N; m=l-1; k=np.exp(K*(np.cos(x[:,None]-x[None,:])-1)); acc=0.0
    def site(v,j,w): return v*w.reshape((1,)*j+(N,)+(1,)*(m-1-j))
    def column(v,i):
        v=site(v,0,np.exp(K*(np.cos(x-f(i,0))-1))); v=site(v,m-1,np.exp(K*(np.cos(x-f(i,l))-1)))
        for j in range(m-1): v=v*k.reshape((1,)*j+(N,N)+(1,)*(m-2-j))
        return v
    v=np.ones((N,)*m)
    for j in range(m): v=site(v,j,np.exp(K*(np.cos(x-f(0,j+1))-1)))
    v=column(v,1)
    for i in range(2,l):
        for j in range(m): v=np.moveaxis(np.tensordot(k,v,axes=(1,j)),0,j)
        v=column(v,i); s=v.max(); v/=s; acc+=math.log(s)
    for j in range(m): v=site(v,j,np.exp(K*(np.cos(x-f(l,j+1))-1)))
    side=sum(1-math.cos(f(i+1,0)-f(i,0)) for i in range(l))+sum(1-math.cos(f(0,j+1)-f(0,j)) for j in range(l))
    return math.log(v.sum())+acc-K*side
def Q_block(l,f,K,h=0.3,cache={}):
    if (l,K) not in cache: cache[(l,K)]=logZ_block(l,lambda i,j:0.0,K)
    z=cache[(l,K)]; q=[2*(z-logZ_block(l,lambda i,j:t*f(i,j),K))/t**2 for t in (h,h/2,h/4)]
    r=[(4*q[1]-q[0])/3,(4*q[2]-q[1])/3]; return (16*r[1]-r[0])/15
lin=lambda a,b:(lambda i,j:a*i+b*j)
def strip_c(n,K):
    """n c(n) from the top eigenvalue of the transfer operator along the walls"""
    N={2:32,3:28,4:24,5:20,6:16}[n]; m=n-1; x=2*math.pi*np.arange(N)/N; k=np.exp(K*(np.cos(x[:,None]-x[None,:])-1))
    def lam(ph):
        w=np.ones((N,)*m)
        w=w*np.exp(K/2*(np.cos(x)-1)).reshape((N,)+(1,)*(m-1))*np.exp(K/2*(np.cos(x-ph)-1)).reshape((1,)*(m-1)+(N,))
        for j in range(m-1): w=w*np.sqrt(k).reshape((1,)*j+(N,N)+(1,)*(m-2-j))
        v=w.copy(); old=0
        for it in range(4000):
            v/=np.linalg.norm(v); u=w*v
            for j in range(m): u=np.moveaxis(np.tensordot(k,u,axes=(1,j)),0,j)
            u=w*u; new=float((u*v).sum()); v=u
            if abs(new-old)<1e-15*new and it>30: break
            old=new
        return math.log(new)
    z=lam(0.0); q=[2*(z-lam(h))/h**2 for h in (.3,.15)]; return n*(4*q[1]-q[0])/3
def blocks(K,lmax):
    kap={}
    for l in range(2,lmax+1):
        v=[Q_block(l,lin(a,b),K)/l**2 for a,b in ((1/l,0),(0,1/l),(.6/l,.8/l),(-.8/l,.6/l))]; v=[l**2*t for t in v]; kap[l]=v[0]
        chk("isotropy l=%d"%l,max(v)-min(v),0,2e-6); chk("kappa <= K",v[0],K); mem()
    nc={n:strip_c(n,K) for n in range(2,lmax+1)}; nc[1]=K
    for l in kap:
        chk("l c(l) <= kappa_l",nc[l],kap[l])
        for d in range(2,l):
            if l%d==0: chk("gluing kappa_%d <= kappa_%d"%(l,d),kap[l],kap[d])
    for a in nc:
        for b in nc:
            if a+b in nc: chk("series law",a/nc[a]+b/nc[b],(a+b)/nc[a+b])
    print("K=%.2f kappa_l :"%K,"  ".join("%d:%.4f"%t for t in kap.items())); print("       n c(n)  :","  ".join("%d:%.4f"%t for t in sorted(nc.items())))
    rng=np.random.default_rng(3)
    for l,d in ((4,2),(6,3),(6,2)):
        if l>lmax: continue
        for _ in range(3):
            F=rng.normal(size=(l+1,l+1))*.5; f=lambda i,j:F[i,j]
            parts=sum(Q_block(d,(lambda i,j,I=I,Jj=Jj:F[I+i,Jj+j]),K) for I in range(0,l,d) for Jj in range(0,l,d)); q=Q_block(l,f,K)
            chk("gluing, random data",q,parts); chk("gradient bound",q,K*sum((F[i+1,j]-F[i,j])**2+(F[j,i+1]-F[j,i])**2 for i in range(l) for j in range(l)))
        A=rng.normal(size=(l+1,l+1))*.4; Bm=rng.normal(size=(l+1,l+1))*.4; q=lambda M:Q_block(l,lambda i,j:M[i,j],K)
        chk("quadratic form",abs(q(A+Bm)+q(A-Bm)-2*q(A)-2*q(Bm)),0,2e-5)
    return kap,nc
def harmonic(free,val,mask):
    from scipy.sparse import coo_matrix; from scipy.sparse.linalg import spsolve
    idx=-np.ones(mask.shape,int); idx[free]=np.arange(free.sum()); r,c,d=[],[],[]; b=np.zeros(free.sum()); deg=np.zeros(free.sum())
    for ax in (0,1):
        for s in (1,-1):
            nb=np.roll(idx,s,ax)[free]; mk=np.roll(mask,s,ax)[free]; vl=np.roll(val,s,ax)[free]; me=idx[free]
            deg+=mk; t=nb>=0; r.append(me[t]); c.append(nb[t]); d.append(-np.ones(t.sum())); b+=np.where(mk&~t,vl,0)
    r.append(idx[free]); c.append(idx[free]); d.append(deg); u=val.copy()
    u[free]=spsolve(coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(c)))).tocsr(),b); return u
def glued_bound(u,mask,free,K,l=3):
    """Lemma 5.4 at finite r: sum over blocks of Q_B(u); blocks that are not completely inside are bounded by K sum |grad u|^2"""
    n=mask.shape[0]; tot=0.0
    for I in range(0,n-l-1,l):
        for J in range(0,n-l-1,l):
            m=mask[I:I+l+1,J:J+l+1]; v=u[I:I+l+1,J:J+l+1]
            if not m.any(): continue
            g=(((v[1:,:-1]-v[:-1,:-1])**2)*(m[1:,:-1]&m[:-1,:-1])).sum()+(((v[:-1,1:]-v[:-1,:-1])**2)*(m[:-1,1:]&m[:-1,:-1])).sum()
            if g==0: continue
            if m.all() and free[I+1:I+l,J+1:J+l].all(): tot+=Q_block(l,lambda i,j:(v[i,j]-v[0,0])*40,K)/1600 if np.ptp(v)<.02 else Q_block(l,lambda i,j:v[i,j]-v[0,0],K)
            else: tot+=K*g
    return tot
def ring(r,h,K,sweeps,seed,disc=False):
    """curvature Q of the cost of a twist between S_r and S_hr (both rigid); disc: only the part in the disc of radius 4hr around a point at distance 4hr from x=0"""
    R=int(h*r)+5; g=np.arange(-R-1,R+2); X,Y=np.meshgrid(g,g,indexing="ij"); d=np.hypot(X,Y); mask=(d>=r)&(d<h*r+2)
    if disc: mask&=np.hypot(X-4*h*r,Y)<=4*h*r
    inner=mask&(d<r+2); outer=mask&(d>=h*r); free=mask&~inner&~outer; u=harmonic(free,outer.astype(float),mask)
    bx=mask&np.roll(mask,-1,0); by=mask&np.roll(mask,-1,1); ax=np.where(bx,np.roll(u,-1,0)-u,0); ay=np.where(by,np.roll(u,-1,1)-u,0); cap=(ax**2+ay**2).sum()
    rng=np.random.default_rng(seed); th=np.zeros(mask.shape); par=[free&((X+Y)%2==p) for p in (0,1)]; z=mask*np.exp(1j*th); A=[];S=[]
    for t in range(sweeps):
        for step in range(4):
            for p in par:
                f=sum(np.roll(z,s,a) for a in (0,1) for s in (1,-1))[p]
                if step==0: z[p]=np.exp(1j*rng.vonmises(np.angle(f),K*np.abs(f)))
                else: z[p]=(f*f/np.abs(f)**2)*np.conj(z[p])
        if t>=sweeps//10:
            gx=np.roll(z,-1,0)*np.conj(z); gy=np.roll(z,-1,1)*np.conj(z); A.append(K*((ax**2*gx.real).sum()+(ay**2*gy.real).sum())); S.append(K*((ax*gx.imag).sum()+(ay*gy.imag).sum()))
    A,S=np.array(A),np.array(S); nb=20; k=len(A)//nb; e=np.array([A[i*k:(i+1)*k].mean()-(S[i*k:(i+1)*k]**2).mean() for i in range(nb)])
    return free.sum(),cap,e.mean(),e.std(ddof=1)/math.sqrt(nb),glued_bound(u,mask,free,K)
if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="control":
        # three grid points are too few: the angles then have only a threefold symmetry and the isotropy must be refused
        GRID[3]=3; v=[Q_block(3,lin(a/3,b/3),1.2) for a,b in ((1,0),(0,1),(.6,.8),(-.8,.6))]; print("coarse grid:",v); chk("isotropy, coarse grid",max(v)-min(v),0,2e-6); print("RESULT","OK" if bad==0 else "FAIL"); sys.exit(bad>0)
    for K in (.6,1.2,1.6):
        kap,nc=blocks(K,6); print("blocks: checks",count,"violations",bad,"memory %.0f MB"%mem(),flush=True)
        if K<1: continue
        L=max(kap)
        for disc in (False,True):
            for r,sw in ((4,1500),(8,2000),(16,2500),(32,3000)):
                n,cap,q,e,gl=ring(r,2.0,K,sw,100+r,disc)
                chk("ring: Q <= K sum |grad u|^2",q-4*e,K*cap); chk("ring: Q <= glued blocks",q-4*e,gl)
                print("  %s r=%2d, 2r=%2d: sites %5d  Q=%.4f(%.4f)  Q/capacity=%.4f(%.4f), glued blocks of side 3: %.4f  [kappa_%d=%.4f]  capacity*log2/%s=%.4f"%("half ring" if disc else "ring     ",r,2*r,n,q,e,q/cap,e/cap,gl/cap,L,kap[L],"pi" if disc else "2pi",cap*math.log(2)/(math.pi if disc else 2*math.pi)),flush=True)
    print("checks",count,"violations",bad,"memory %.0f MB"%mem()); print("RESULT","OK" if bad==0 else "FAIL"); sys.exit(bad>0)
