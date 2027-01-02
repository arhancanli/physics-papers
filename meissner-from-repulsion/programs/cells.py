"""Rings of four sites with on-site repulsion, flux alpha through the ring; exact diagonalisation.
Part 1: energies E_N(alpha), N=2,3,4; binding; K_cell = max (E(0)-E(a))/a^2.
Part 2: two mirrored rings (site energies +nu,-nu): second-order pair hop u and repulsion ratio D for several links.
Part 3: mirror inequality E(a1,a2,A) >= [E(a1,a1,0)+E(a2,a2,0)]/2 with random fields, and two controls that must fail."""
import numpy as np, itertools, sys, resource
from scipy.sparse.linalg import eigsh, LinearOperator, cg
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def basis(n,k): return [sum(1<<i for i in c) for c in itertools.combinations(range(n),k)]
def hop(n,k,T):
    B=basis(n,k); ix={b:i for i,b in enumerate(B)}; M=np.zeros((len(B),len(B)),complex)
    for b in B:
        for j in range(n):
            if b>>j&1:
                for i in range(n):
                    if T[i,j]!=0 and (i==j or not b>>i&1):
                        c=b^(1<<j); s=bin(c&((1<<j)-1)).count('1')+bin(c&((1<<i)-1)).count('1')
                        M[ix[c|(1<<i)],ix[b]]+=(-1)**s*T[i,j]
    return M
def docc(n,a,b): return np.array([[bin(x&y).count('1') for y in basis(n,b)] for x in basis(n,a)],float)
def sector(n,T,U,a,b,vec=False,k=1):
    Ta,Tb=hop(n,a,T),hop(n,b,T); D=U*docc(n,a,b)+U*(n/4-(a+b)/2); sh=D.shape; d=D.size
    f=lambda v:(Ta@v.reshape(sh)+v.reshape(sh)@Tb.T+D*v.reshape(sh)).ravel()
    if d<=400:
        M=np.array([f(e) for e in np.eye(d,dtype=complex)]).T; w,v=np.linalg.eigh(M)
    else:
        w,v=eigsh(LinearOperator((d,d),matvec=f,dtype=complex),k=max(k,2),which='SA',tol=1e-11); o=np.argsort(w); w,v=w[o],v[:,o]
    return (w,v.T.reshape((-1,)+sh)) if vec else w
def ring(al,nu=0.,t=1.):
    T=np.zeros((4,4),complex)
    for i in range(4): T[i,(i+1)%4]=-t*np.exp(1j*al/4); T[(i+1)%4,i]=-t*np.exp(-1j*al/4)
    return T+nu*np.eye(4)
def E(N,U,al): 
    return min(sector(4,ring(al),U,a,N-a)[0] for a in range((N+1)//2,min(N,4)+1))
def two(a1,a2,nu1,nu2,links,tp,A):
    T=np.zeros((8,8),complex); T[:4,:4]=ring(a1,nu1); T[4:,4:]=ring(a2,nu2)
    for (i,j,s),p in zip(links,A): T[i,4+j]+=-tp*s*np.exp(1j*p); T[4+j,i]+=-tp*s*np.exp(-1j*p)
    return T
def Emin(T,U,secs): return min(sector(8,T,U,a,b)[0] for a,b in secs)
LINKS={'four equivalent, pi':[(i,i,(-1)**i) for i in range(4)],'planar two, pi':[(1,0,1),(2,3,-1)],'one bond':[(1,0,1)],
 'diagonal two (i=0,2)':[(0,0,1),(2,2,1)],'four equivalent, flux 0':[(i,i,1) for i in range(4)],'planar two, flux 0':[(1,0,1),(2,3,1)]}
def second(U,links,mirror=True):
    nu=(E(2,U,0)-E(4,U,0))/2; n2=-nu if mirror else nu
    g={}
    for N in (2,4,6):
        w,v=sector(4,ring(0),U,N//2,N//2,True); g[N]=v[0].real*np.sign(v[0].real.flat[np.argmax(abs(v[0]))])
    st2=(4,6) if mirror else (2,4)          # empty, full for the second ring
    B4={k:basis(4,k) for k in range(5)}
    def prod(N1,N2):   # product state as matrix over 8-site bases; sign: up strings and down strings separately, even counts
        a,b=N1//2,N2//2; B8=basis(8,a+b); ix={x:i for i,x in enumerate(B8)}; M=np.zeros((len(B8),)*2)
        r=np.array([[ix[p|(q<<4)] for q in B4[b]] for p in B4[a]])
        for i in range(len(B4[a])):
            for j in range(len(B4[a])):
                M[np.ix_(r[i],r[j])]=g[N1][i,j]*g[N2]
        return M
    S={(p,q):prod((2,4)[p],st2[q]) for p in (0,1) for q in (0,1)}
    T0=two(0,0,nu,n2,links,0,[0]*99); V=two(0,0,0,0,links,1,[0]*99)-two(0,0,0,0,links,0,[0]*99)
    out={}; vec={}
    for key,M in S.items():
        n=M.shape[0]; k=[q for q in range(9) if len(basis(8,q))==n]; k=(2+4*0+ (2,4)[key[0]]+st2[key[1]]-2)//2
        Ta=hop(8,k,T0).real; Va=hop(8,k,V).real; D=U*docc(8,k,k)+U*(2-k)
        h=lambda v:(Ta@v+v@Ta.T+D*v); e=(M*h(M)).sum(); res=np.abs(h(M)-e*M).max(); assert res<1e-8,res
        r=Va@M+M@Va.T; d=M.size
        x,info=cg(LinearOperator((d,d),matvec=lambda v:(h(v.reshape(n,n))-e*v.reshape(n,n)).ravel(),dtype=float),r.ravel(),rtol=1e-10,maxiter=3000); assert info==0
        vec[key]=(r.ravel(),x); out[key]=-(r.ravel()@x)
    u=-(vec[(0,1)][0]@vec[(1,0)][1]); Dd=((out[0,0]+out[1,1])-(out[0,1]+out[1,0]))/2/abs(u)
    return u,Dd,out
if __name__=='__main__':
    part=sys.argv[1]
    if part=='1':
        al=np.linspace(0,np.pi,25)
        for U in (.1,.5,1,2,3,4,4.5):
            e={N:np.array([E(N,U,a) for a in al]) for N in (2,3,4)}
            K={N:max((e[N][0]-e[N][1:])/al[1:]**2) for N in e}; c={N:2*(e[N][1]-e[N][0])/al[1]**2 for N in e}
            print('U=%.1f binding 2E3-E2-E4=%.5f'%(U,2*e[3][0]-e[2][0]-e[4][0]),' curvature N=2,3,4: %.4f %.4f %.4f'%tuple(c[N] for N in (2,3,4)),' E(pi)-E(0): %.4f %.4f %.4f'%tuple(e[N][-1]-e[N][0] for N in (2,3,4)),' K: %.4f %.4f %.4f'%tuple(K[N] for N in (2,3,4)))
    if part=='2':
        for name,l in LINKS.items():
            print(name); 
            for U in (.5,1,2,3,4): 
                r=[second(U,l,m) for m in (True,False)]
                print('  U=%.1f mirrored: u=%.5f D=%.4f   not mirrored: u=%.5f D=%.4f'%(U,r[0][0],r[0][1],r[1][0],r[1][1]))
    if part=='3':
        rng=np.random.default_rng(5); U=2.; nu=(E(2,U,0)-E(4,U,0))/2; tp=.3
        secs=[(a,b) for a in range(2,7) for b in range(2,a+1) if a-b<=1 and a+b in (6,7,8,9,10)]
        for name,links,n2 in (('mirrored, pi',LINKS['four equivalent, pi'],-nu),('CONTROL flux 0',LINKS['four equivalent, flux 0'],-nu),('CONTROL not mirrored',LINKS['four equivalent, pi'],nu)):
            m=[]
            for r in range(5):
                a1,a2=rng.uniform(-3,3,2)*(1 if r else 0); A=rng.uniform(-3,3,4)
                F=lambda p,q,B:Emin(two(p,q,nu,n2,links,tp,B),U,secs)
                m.append(F(a1,a2,A)-(F(a1,a1,[0]*4)+F(a2,a2,[0]*4))/2)
            print(name,' '.join('%.6f'%x for x in m))
    print('peak MB %.0f'%peak())
