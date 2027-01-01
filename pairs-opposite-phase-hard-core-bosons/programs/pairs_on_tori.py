# Hard-core bosons on tori, t = 1, N particles, ground state. P_k = V^-1 sum_z cos(kz) D(z), D(z) = sum_x <b0*^2 b_x b_(x+z)>
import numpy as np, itertools as it, resource, sys
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
rng=np.random.default_rng(20270101)
def peak(): 
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: sys.exit('memory %.0f'%m)
    return m
class Torus:
    def __init__(s,dims,N):
        s.dims=dims; s.N=N; s.r=list(it.product(*[range(d) for d in dims])); s.V=len(s.r); ix={r:i for i,r in enumerate(s.r)}
        b=set()
        for r in s.r:
            for a,d in enumerate(dims):
                q=list(r); q[a]=(q[a]+1)%d; i,j=ix[r],ix[tuple(q)]
                if i!=j: b.add((min(i,j),max(i,j)))
        st=np.array([sum(1<<i for i in c) for c in it.combinations(range(s.V),N)],dtype=np.int64); st.sort(); s.st=st; n=len(st)
        R=[];C=[]; diag=np.zeros(n)
        for i,j in b:
            oi=(st>>i)&1; oj=(st>>j)&1; diag+=oi*oj; w=np.nonzero(oi!=oj)[0]; R.append(w); C.append(np.searchsorted(st,st[w]^((1<<i)|(1<<j))))
        R=np.concatenate(R);C=np.concatenate(C); s.K=sp.csr_matrix((-np.ones(len(R)),(R,C)),shape=(n,n)); s.U=diag
        s.zi=np.array([[ix[tuple((a-b)%d for a,b,d in zip(s.r[i],s.r[j],dims))] for j in range(s.V)] for i in range(s.V)])
        s.sm=np.array(sorted(sum(1<<i for i in c) for c in it.combinations(range(s.V),N-2)),dtype=np.int64)
        s.ks=list(it.product(*[range(d//2+1) for d in dims])); s.ks=[k for k in s.ks if list(k)==sorted(k)]; s.v0=None
        s.gam=[np.mean([np.cos(2*np.pi*a/d) for a,d in zip(k,dims)]) for k in s.ks]
    def gs(s,D):   # V = 2 t D, t = 1
        H=s.K+sp.diags(2*D*s.U); w,v=eigsh(H,k=1,which='SA',v0=s.v0,tol=1e-12); f=v[:,0]; f=f*np.sign(f.sum()); s.v0=f; return f
    def P(s,f):
        pr=[]; phi=np.zeros(len(s.sm))
        for i in range(s.V):
            for j in range(i):
                m=(1<<i)|(1<<j); w=np.nonzero((s.st&m)==m)[0]; q=np.searchsorted(s.sm,s.st[w]^m); np.add.at(phi,q,2*f[w]/s.V); pr.append((i,j,w,q))
        Dz=np.zeros(s.V)
        for i,j,w,q in pr:
            x=(phi[q]*f[w]).sum(); Dz[s.zi[i,j]]+=x; Dz[s.zi[j,i]]+=x
        R=np.array(s.r); return np.array([sum(Dz*np.cos(2*np.pi*(R*(np.array(k)/np.array(s.dims))).sum(1))) for k in s.ks])/s.V
def crit(T,ik,lo=.9,hi=12.):
    g=lambda D:T.P(T.gs(D))[ik]
    if g(hi)<=0: return None
    for _ in range(18):
        m=(lo+hi)/2
        if g(m)>1e-13: hi=m
        else: lo=m
    return (lo+hi)/2
ok=True
for dims,Ns in (((4,),(2,)),((4,4),(2,3,4,5,6,7,8)),((16,),(4,8)),((6,6),(2,3)),((4,4,3),(2,3))):
    for N in Ns:
        T=Torus(dims,N); out=[]; worst=-9
        for D in (-1.,-.5,0.,.5,.9,.99): 
            p=T.P(T.gs(D)); worst=max(worst,max(p[1:]/p[0]))
        p1=T.P(T.gs(1.)); ev=all(d%2==0 for d in dims); ok&=worst<0 and max(p1[1:]/p1[0])<1e-10
        c=[(g,crit(T,i)) for i,(k,g) in enumerate(zip(T.ks,T.gam)) if g<-1e-9]
        if ev: ok&=abs(c[-1][1]-1)<1e-4
        if N==2 and len(set(dims))==1: ok&=all(abs(x+1/g)<1e-3 for g,x in c)
        print(dims,'N',N,'| largest P_k/P_0, k != 0, V/2t in (-1,-.5,0,.5,.9,.99): %.1e, at 1: %.0e'%(worst,max(p1[1:]/p1[0])),'| sign change at V/2t =',', '.join('%s (line %.3f)'%('%.4f'%x if x else 'none below 12',-1/g) for g,x in c),flush=True)
T=Torus((4,4),4); up=max(T.P(T.gs(1.5))[1:]); dn=max(T.P(T.gs(-2.5))[1:]); print('controls outside |V| <= 2t must be positive: V = 3t %.2e, V = -5t %.2e'%(up,dn)); ok&=up>1e-6 and dn>1e-6
print('peak MB %.0f'%peak(),'| ALL AS STATED' if ok else '| FAILED'); sys.exit(0 if ok else 1)
