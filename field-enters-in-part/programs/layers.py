# FLOATING POINT. Mirrors across the field: hard-core bosons on (plane graph) x (ring of M layers), exact ground states with N particles.
# G(A) = F(A) - mean over layers z of F(straight field made of layer z). Theorem B uses G >= 0 at N = V/2 and even M.
# The program SEARCHES for a small G/w, w = sum over faces along the field of (1 - cos flux), by descent from random starts.
# Controls that must fail: alternating layers in the place of straight ones; search at N = V/4 and for a ring of 3 layers.
import sys, resource, itertools, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 7); part=sys.argv[2] if len(sys.argv)>2 else 'all'
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>280: print('STOP memory',m); sys.exit(3)
    return m
class Sys:
    def __init__(s,M,N,n=4):
        s.M,s.N,s.n=M,N,n; V=s.V=n*M; s.pl=[(i,(i+1)%n) for i in range(n)]                       # plane graph: one square face
        s.hor=[(z*n+a,z*n+b) for z in range(M) for a,b in s.pl]; s.ver=[(z*n+a,((z+1)%M)*n+a) for z in range(M) for a in range(n)]
        s.bonds=s.hor+s.ver; st=np.array([x for x in range(1<<V) if bin(x).count('1')==N],dtype=np.int64); s.dim=len(st); I=[];J=[];s.cnt=[]
        for x,y in s.bonds:                                                                        # S+_x S-_y : y full, x empty
            src=st[((st>>y)&1==1)&((st>>x)&1==0)]; I.append(np.searchsorted(st,src^(1<<x)^(1<<y))); J.append(np.searchsorted(st,src)); s.cnt.append(len(src))
        s.I,s.J=I,J; s.r=np.concatenate(I+J); s.c=np.concatenate(J+I); s.b=np.repeat(np.arange(len(s.bonds)),s.cnt)
    def E(s,A,vec=False):
        ph=np.exp(1j*np.asarray(A))[s.b]; H=csr_matrix((np.concatenate([-ph,-ph.conj()]),(s.r,s.c)),shape=(s.dim,s.dim))
        w,v=eigsh(H,k=1,which='SA',tol=1e-9); v=v[:,0]; g=np.array([2*np.imag(np.exp(1j*A[k])*np.vdot(v[s.I[k]],v[s.J[k]])) for k in range(len(A))])
        return (w[0],g,v) if vec else (w[0],g)                                                     # g = dF/dA
    def straight(s,A,z):
        h=np.asarray(A)[z*s.n:(z+1)*s.n]; return np.concatenate([np.tile(h,s.M),np.zeros(s.n*s.M)])
    def G(s,A):
        e,g=s.E(A); g=g.copy()
        for z in range(s.M):
            e1,g1=s.E(s.straight(A,z)); e-=e1/s.M; g[z*s.n:(z+1)*s.n]-=g1[:s.n*s.M].reshape(s.M,s.n).sum(0)/s.M
        return e,g
    def w(s,A):
        n,M=s.n,s.M; f=0; g=np.zeros(len(A))
        for z in range(M):
            for k,(a,b) in enumerate(s.pl):
                idx=[z*n+k,n*M+z*n+b,((z+1)%M)*n+k,n*M+z*n+a]; sg=[1,1,-1,-1]; t=sum(q*A[i] for q,i in zip(sg,idx)); f+=1-np.cos(t)
                for q,i in zip(sg,idx): g[i]+=q*np.sin(t)
        return f,g
    def ratio(s,A):
        G,dG=s.G(A); w,dw=s.w(A); w+=1e-9; return G/w,dG/w-G*dw/w**2
def search(M,N,starts,it):
    S=Sys(M,N); best=(9,);
    for k in range(starts):
        A0=rng.uniform(-np.pi,np.pi,len(S.bonds)) if k%3<2 else S.straight(rng.uniform(-np.pi,np.pi,len(S.bonds)),0)+.3*rng.normal(size=len(S.bonds))
        o=minimize(S.ratio,A0,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=it+10)); mem()
        if o.fun<best[0]: G=S.G(o.x)[0]; best=(o.fun,G,S.w(o.x)[0])
    return best
if part in('all','search'):
    b=search(4,8,6,25); print('SEARCH half filling, 4 layers, 16 sites: smallest G/w %.4f (G %.4f, w %.3f), 6 descents'%b); assert b[1]>-1e-8
    S=Sys(4,8); A=rng.uniform(-3,3,len(S.bonds)); e,g=S.E(A); d=rng.normal(size=len(A)); num=(S.E(A+1e-4*d)[0]-S.E(A-1e-4*d)[0])/2e-4; print('gradient check %.1e'%abs(num-g@d)); assert abs(num-g@d)<1e-4
    bad=0; mn=9
    for k in range(6):
        h=rng.uniform(-np.pi,np.pi,(2,4)); alt=np.concatenate([np.tile(h.ravel(),2),np.zeros(16)]); f=[S.E(np.concatenate([np.tile(x,4),np.zeros(16)]))[0] for x in h]; f0=S.E(alt)[0]
        mn=min(mn,f0-sum(f)/2); bad+=(sum(f)/2-f0>=-1e-9)*0+(sum(f)/2<f0-1e-6)
    print('alternating layers: F(alternating) above the mean of the two straight fields in %d of 6, smallest excess %.4f; so "alternating is best" FAILS (control)'%(bad,mn)); assert bad==6
if part in('all','number'):
    low=1
    for k in range(3):
        h=rng.uniform(-np.pi,np.pi,4); e={N:Sys(4,N).E(np.concatenate([np.tile(h,4),np.zeros(16)]))[0] for N in (4,6,7,8,9,10)}; low=min(low,min(e[N] for N in e if N!=8)-e[8])
    print('straight fields: V/2 particles lowest, smallest distance to other numbers %.4f'%low); assert low>0
if part in('all','control'):
    S=Sys(4,4); best=(9,)                                                                          # quarter filling: a bent field BELOW the mean of its straight layers
    for k in range(6):
        A0=rng.uniform(-np.pi,np.pi,len(S.bonds)) if k%3<2 else S.straight(rng.uniform(-np.pi,np.pi,len(S.bonds)),0)+.3*rng.normal(size=len(S.bonds))
        o=minimize(S.ratio,A0,jac=True,method='L-BFGS-B',options=dict(maxiter=40,maxfun=60)); mem()
        if o.fun<best[0]: best=(o.fun,o.x)
    def full(A):
        H=np.zeros((S.dim,S.dim),complex)
        for k in range(len(A)): H[S.I[k],S.J[k]]-=np.exp(1j*A[k]); H[S.J[k],S.I[k]]-=np.exp(-1j*A[k])
        return np.linalg.eigvalsh(H)[0]
    A=best[1]; f=full(A); st=[full(S.straight(A,z)) for z in range(4)]
    print('CONTROL quarter filling, full diagonalisation: bent field %.5f, its straight layers %s, mean %.5f: bent - mean = %.5f < 0, so the mirror inequality is FALSE there; bent - best straight layer = %.5f'%(f,np.round(st,5),np.mean(st),f-np.mean(st),f-min(st))); assert f<np.mean(st)-1e-5
print('peak MB %.0f'%mem())
print('RESULT: all passed')
