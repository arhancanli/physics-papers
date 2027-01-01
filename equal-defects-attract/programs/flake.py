# Exact traces, hexagon and hexagon with two pendant sites, electrons with spin, on-site U.
# Gram matrix G[i,j] = Z(left part i, mirror image of left part j) must be positive semidefinite (Theorem 1). Controls must fail.
import numpy as np, itertools as it, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
CACHE={}
def ops(N,n):
    if (N,n) in CACHE: return CACHE[N,n]
    B=[sum(1<<i for i in c) for c in it.combinations(range(N),n)]; ix={b:i for i,b in enumerate(B)}; L=[]
    for x in range(N):
        for y in range(N):
            I=[];J=[];S=[]
            for j,b in enumerate(B):
                if b>>y&1:
                    b1=b^(1<<y); s=bin(b1&((1<<y)-1)).count('1')
                    if not b1>>x&1:
                        b2=b1|(1<<x); s+=bin(b1&((1<<x)-1)).count('1'); I.append(ix[b2]);J.append(j);S.append((-1)**s)
            L.append((x,y,np.array(I,int),np.array(J,int),np.array(S,float)))
    occ=np.array([[b>>x&1 for x in range(N)] for b in B],float).reshape(len(B),N)
    CACHE[N,n]=(L,occ); return CACHE[N,n]
def K(h,n):
    N=len(h); L,occ=ops(N,n); M=np.zeros((len(occ),)*2,h.dtype)
    for x,y,I,J,S in L:
        if h[x,y]!=0 and len(I): np.add.at(M,(I,J),h[x,y]*S)
    return M,occ
def logZ(hu,hd,U,Ts):   # H = sum h_xy c*_x c_y (diagonal part: d (n-1/2)) + U (n-1/2)(n-1/2)
    N=len(U); E=[]; c0=-(np.trace(hu)+np.trace(hd)).real/2
    for a in range(N+1):
        Ku,oa=K(hu,a)
        for b in range(N+1):
            Kd,ob=K(hd,b); H=np.kron(Ku,np.eye(len(ob)))+np.kron(np.eye(len(oa)),Kd)
            H[np.diag_indices(len(H))]+=(((oa-.5)*U)@(ob-.5).T).ravel()+c0
            E.append(np.linalg.eigvalsh(H))
    E=np.concatenate(E); e=E.min(); return np.array([-e/T+np.log(np.exp(-(E-e)/T).sum()) for T in Ts])
def gram(parts,cut,eL,Ts,wrong=None,mu=0.):
    # parts: (hu,hd,U,keep); cut: list of (site, t); rule of the image: h_R[y,x] = -e_x e_y h_L[y,x]
    m=len(eL); G=np.zeros((len(Ts),len(parts),len(parts)))
    for i,(hu,hd,U,k) in enumerate(parts):
        for j,(gu,gd,W,q) in enumerate(parts):
            if j<i and wrong is None: G[:,i,j]=G[:,j,i]; continue
            sg=-np.outer(eL,eL); big=[]
            for a,b in ((hu,gu),(hd,gd)):
                M=np.zeros((2*m,2*m),complex); M[:m,:m]=a; R=sg*b
                if wrong=='same': R=np.where(np.eye(m)>0,b,sg*b)      # equal potentials instead of opposite ones
                if wrong=='t2': R=np.where(sg<0,b*(1-np.eye(m)),b)    # equal second-neighbour hopping on both sides
                M[m:,m:]=R
                for x,t in cut: M[x,m+x]=M[m+x,x]=-t
                M-=mu*np.eye(2*m); big.append(M)
            keep=np.array([x for x in range(m) if k[x]]+[m+x for x in range(m) if q[x]])
            UU=np.concatenate([U,W])[keep]; f=np.ix_(keep,keep); miss=2*m-len(keep)
            a,b=big[0][f],big[1][f]
            if abs(a.imag).max()+abs(b.imag).max()<1e-14: a,b=a.real,b.real
            G[:,i,j]=logZ(a,b,UU,Ts)+miss*np.log(4.)
    d=np.einsum('tii->ti',G)/2; return np.exp(G-d[:,:,None]-d[:,None,:])   # scaled to diagonal 1
def low(G): return [float(np.linalg.eigvalsh((g+g.T)/2).min()) for g in G]
Ts=[.15,.4,1.]; e3=np.array([1,-1,1.])
def rnd(mode):
    h=np.zeros((3,3),complex); w=rng.normal(size=2)+1j*rng.normal(size=2)
    h[0,1],h[1,2]=w; hu=h+h.conj().T; hd=hu.copy()
    if mode in('full','t2'):
        z=rng.normal()+1j*rng.normal()*(mode=='full'); 
        for g in(hu,hd): g[0,2]+=z; g[2,0]+=np.conj(z)
    if mode in('full','same'):
        d=rng.normal(size=3)*1.5; b=rng.normal(size=3)*(mode=='full'); hu=hu+np.diag(d+b); hd=hd+np.diag(d-b)
    return hu,hd,rng.uniform(-6,8,3),rng.random(3)>.15
bad=0; worst=1
for k in range(6):
    worst=min(worst,min(low(gram([rnd('full') for _ in range(4)],[(0,rng.uniform(.3,2)),(2,rng.uniform(.3,2))],e3,Ts))))
print('hexagon, general left parts (complex hopping, second neighbours, potential, field, U of any sign, missing sites): smallest eigenvalue (diagonal scaled to 1), worst of 18 Gram matrices',worst,flush=True); bad+=worst<-1e-9
for name,cut,kw in (('CONTROL condition (S) broken: one bond through the mirror with the other sign',[(0,1.),(2,-1.)],{}),('CONTROL not neutral, mu = 1',[(0,1.),(2,1.)],dict(mu=1.)),
  ('CONTROL equal potentials on both sides',[(0,1.),(2,1.)],dict(wrong='same')),('CONTROL equal second-neighbour hopping on both sides',[(0,1.),(2,1.)],dict(wrong='t2'))):
    lo=1
    for k in range(3): lo=min(lo,min(low(gram([rnd(kw.get('wrong','real')) for _ in range(4)],cut,e3,Ts,**kw))))
    print(name,'-> lowest',lo,'FAILS as it must' if lo<-1e-9 else 'DID NOT FAIL',flush=True); bad+=lo>=-1e-9
# eight sites: chain a b c d on the left, a and c bonded through the mirror; one missing site on each side
h=np.zeros((4,4))
for x in range(3): h[x,x+1]=h[x+1,x]=-1.
e4=np.array([1,-1,1,-1.])
for U in (-8.,-2.,0.,2.,4.,8.,16.):
    P=[(h,h,np.full(4,U),np.arange(4)!=l) for l in range(4)]; G=gram(P,[(0,1.),(2,1.)],e4,Ts)
    gap=[min(-np.log(g[i,j]**2/(g[i,i]*g[j,j])) for i in range(4) for j in range(i)) for g in G]
    print('eight sites U',U,'lowest eigenvalue',['%.1e'%v for v in low(G)],'smallest (2F(l,r)-F(l,l*)-F(r*,r))/T at T=.15,.4,1:',['%.1e'%v for v in gap],flush=True); bad+=min(low(G))<-1e-9 or min(gap)<=0
P=[(h,h,np.full(4,4.),np.arange(4)!=l) for l in range(4)]; G=gram(P,[(0,1.),(2,1.)],e4,Ts,mu=1.5,wrong='no')
print('CONTROL eight sites U=4, mu=1.5: lowest eigenvalue','%.1e'%min(low(G)),'FAILS as it must' if min(low(G))<-1e-9 else 'DID NOT FAIL'); bad+=min(low(G))>=-1e-9
# same sublattice on the hexagon, U = 4, T = .25
def ring(miss,U,T):
    k=[x for x in range(6) if x not in miss]; h=np.zeros((6,6))
    for x in range(6): h[x,(x+1)%6]=h[(x+1)%6,x]=-1.
    f=np.ix_(k,k); return -T*(logZ(h[f],h[f],np.full(len(k),U),[T])[0]+len(miss)*np.log(4.))
print('hexagon U=4 T=.25 binding of pairs 01,02,03:',[float(round(2*ring([0],4.,.25)-ring([],4.,.25)-ring([0,s],4.,.25),4)) for s in(1,2,3)],' U=0:',[float(round(2*ring([0],0.,.25)-ring([],0.,.25)-ring([0,s],0.,.25),4)) for s in(1,2,3)])
import resource; print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
print('flake.py:','FAILED' if bad else 'ALL PASSED'); sys.exit(bool(bad))
