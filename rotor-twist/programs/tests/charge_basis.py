# Tests in the charge basis (floating point, charges cut at |n| <= c).  Not part of any proof.  Memory below 400 MB, about 90 seconds.
# U = 2r, J = 1.  Every line prints a ratio or a list of violations; the last line is RESULT only if all conditions hold.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, resource, sys, time
rng=np.random.default_rng(7)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>600: print("STOP memory",m); sys.exit(1)
    return m
def ring(L): return L,[(i,(i+1)%L) for i in range(L)]
def torus(a,b):
    B=[]
    for i in range(a):
        for j in range(b):
            if a>2 or i==0: B.append((i*b+j,((i+1)%a)*b+j))
            if b>2 or j==0: B.append((i*b+j,i*b+(j+1)%b))
    return a*b,B
def basis(n,c,N):
    X=np.zeros((1,0),int)
    for k in range(n):
        X=np.concatenate([np.hstack([X,np.full((len(X),1),q)]) for q in range(-c,c+1)])
        if N is not None:
            s=X.sum(1); X=X[np.abs(N-s)<=c*(n-k-1)]
    return X
class Sec:
    def __init__(s,n,c,N):
        s.n,s.c=n,c; s.X=basis(n,c,N); s.w=(2*c+1)**np.arange(n); k=(s.X+c)@s.w; s.o=np.argsort(k); s.k=k[s.o]; s.D=len(s.X); s.key=k; s.cache={}
    def hop(s,x,y):              # conj(u_x) u_y : n_x-1, n_y+1
        if (x,y) not in s.cache:
            ok=np.where((s.X[:,x]>-s.c)&(s.X[:,y]<s.c))[0]; t=s.key[ok]-s.w[x]+s.w[y]
            s.cache[x,y]=sp.csr_matrix((np.ones(len(ok)),(s.o[np.searchsorted(s.k,t)],ok)),shape=(s.D,s.D))
        return s.cache[x,y]
    def quad(s,M):               # sum M_xy conj(u_x) u_y
        R=sp.identity(s.D,format='csr')*np.trace(M)
        for x in range(s.n):
            for y in range(s.n):
                if x!=y and abs(M[x,y])>1e-14: R=R+M[x,y]*s.hop(x,y)
        return R
    def H(s,B,A,U,J,q=0):
        M=np.zeros((s.n,s.n),complex)
        for (x,y),a in zip(B,A): M[x,y]-=J/2*np.exp(1j*a); M[y,x]-=J/2*np.exp(-1j*a)
        if np.abs(M.imag).max()<1e-14: M=M.real
        return s.quad(M)+sp.diags(U/2*((s.X-q)**2).sum(1).astype(float))
def low(H,k=1):
    if H.shape[0]<400: return np.linalg.eigvalsh(H.toarray())[:k]
    return np.sort(sl.eigsh(H.tocsr(),k=k,which='SA',tol=1e-10,return_eigenvectors=False))[:k]
def lap(n,B,A):
    D=np.zeros((n,n),complex)
    for (x,y),a in zip(B,A): D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*a);D[y,x]-=np.exp(-1j*a)
    l,v=np.linalg.eigh(D); return np.maximum(l,0),v
def twist(n,B,phi,L,kind):   # direction 1 bonds
    return [phi/L if kind(b) else 0. for b in B]
t0=time.time()
# 1. operator inequality (*)
worst={}
for name,(n,B),c in (("ring4",ring(4),4),("ring6",ring(6),2),("4x2",torus(4,2),1)):
    for U in (0.5,1,3,8):
        if (name!="ring4" and U<3): continue
        for N in (0,1):
            S=Sec(n,c,N); S0=Sec(n,c,0) if N else S; E0=low(S0.H(B,[0]*len(B),U,1.))[0]
            for tr in range(24 if S.D<400 else 6):
                A=rng.uniform(-np.pi,np.pi,len(B))*rng.choice([0,0.3,1]); l,v=lap(n,B,A)
                t=[rng.uniform(0,1.5,n),rng.uniform(0,.1,n),1-np.sqrt(np.maximum(0,1-l[0]/np.maximum(l,1e-9))),(np.arange(n)==rng.integers(n))*rng.uniform(0,1)][tr%4]
                cost=np.sum(t*np.sqrt(U*l/2)); M=(v*(l*t*(1-t/2)))@v.conj().T
                need=E0-low(S.H(B,A,U,1.)-S.quad(M))[0]
                if cost>1e-6: worst[name]=max(worst.get(name,-9),need/cost)
print("1 (*) needed/allowed cost, must be <= 1:",{k:round(float(x),4) for k,x in worst.items()},"  control: half the cost fails:",max(worst.values())>0.5,flush=True)
# 2. twist energies: (M), upper bound, scaling, monotone in U
bad=[];mn=9
for name,(n,B),c,L,kind in (("ring4",ring(4),4,4,lambda b:True),("ring6",ring(6),2,6,lambda b:True),("4x2",torus(4,2),2,4,lambda b:b[0]%2==b[1]%2)):
    S=Sec(n,c,0); prev=None
    for U in (1.,2.,4.,8.):
        if name=="4x2" and U<4: continue
        e=lambda p:low(S.H(B,twist(n,B,p,L,kind),U,1.))[0]
        ph=np.pi*np.arange(0,9)/8; E=np.array([e(p) for p in ph]); D=E-E[0]
        for i in range(1,9):
            l,_=lap(n,B,twist(n,B,ph[i],L,kind)); m=.5*l[0]*n-np.sqrt(U/2)*np.sum(np.sqrt(l)*(1-np.sqrt(np.maximum(0,1-l[0]/l))))
            nb=sum(map(kind,B))
            if D[i]<m-1e-9 or D[i]>nb*(1-np.cos(ph[i]/L))+1e-9: bad.append((name,U,i))
            mn=min(mn,D[i]/ph[i]**2/(m/ph[i]**2) if m>0 else 9)
        for i in range(9):
            for j in range(i+1):
                if i+j<=8 and D[i+j]+D[i-j]>2*D[i]+2*D[j]+1e-9: bad.append(("par",name,U,i,j))
        if prev is not None and np.any(D>prev+1e-9): bad.append(("mono",name,U))
        prev=D
print("2 twist: violations",bad," smallest exact/bound where the bound is positive %.3f"%mn,"mem %.0f MB"%mem(),flush=True)
# 3. insulator: gaps and twist cost
gm=9
for name,(n,B),deg,cs in (("ring4",ring(4),2,(3,)),("ring6",ring(6),2,(2,)),("ring8",ring(8),2,(1,2)),("4x2",torus(4,2),3,(1,2)),("3x3",torus(3,3),4,(1,))):
    for c in cs:
        S=Sec(n,c,0);S1=Sec(n,c,1); out=[]
        for rr in (1.02,1.3,2,5):
            r=rr*deg; U=2*r; EC=r; e=low(S.H(B,[0]*len(B),U,1.),2); e1=low(S1.H(B,[0]*len(B),U,1.))[0]; Dl=np.sqrt(EC*(EC-deg))
            gm=min(gm,(e1-e[0])/Dl,(e[1]-e[0])/2/Dl); out.append("r/deg=%.2f: E1/D %.3f, neutral/2D %.3f"%(rr,(e1-e[0])/Dl,(e[1]-e[0])/2/Dl))
        print("3",name,"cut",c,"dim",S.D,"; ".join(out),flush=True); mem()
# B. master bound at small U where it is positive
BM=[]
n,B=ring(4)
for U,c in ((.05,8),(.2,6),(.5,5)):
    S=Sec(4,c,0); out=[]
    E0=low(S.H(B,[0]*4,U,1.))[0]
    for ph in (np.pi/2,np.pi):
        A=[ph/4]*4; D=low(S.H(B,A,U,1.))[0]-E0; l,_=lap(4,B,A); m=.5*l[0]*4-np.sqrt(U/2)*np.sum(np.sqrt(l)*(1-np.sqrt(np.maximum(0,1-l[0]/l))))
        BM.append(m/D); out.append("phi=%.2f exact %.4f bound (M) %.4f classical %.4f"%(ph,D,m,4*(1-np.cos(ph/4))))
    print("B ring4 U=%g cut %d:"%(U,c),"; ".join(out),flush=True)
# C. insulator: twist cost against the proved rate
RR=[]
for r in (3.,6.):
    k=np.arccosh(r/2); row=[]
    for LL in (3,4,5,6,7):
        n,B=ring(LL); S=Sec(n,2,0); row.append(low(S.H(B,[np.pi]+[0]*(LL-1),2*r,1.))[0]-low(S.H(B,[0]*LL,2*r,1.))[0])
    row=np.array(row); RR.append(np.log(row[:-1]/row[1:]).min()/k); print("C ring r=%g cost of twist pi, L=3..7:"%r,np.array2string(row,precision=4)," rate per site",np.round(np.log(row[:-1]/row[1:]),2)," proved kappa=%.3f, 2d/r rate %.3f"%(k,np.log(r/2)),flush=True)
# D. truncated correlations: <A(t)A*>-|<A>|^2 <= sum over crossing pairings, at every r
def corr(n,B,c,U):
    S={N:Sec(n,c,N) for N in (0,1,-1)}; E={};V={}
    for N in S: E[N],V[N]=np.linalg.eigh(S[N].H(B,[0]*len(B),U,1.).toarray())
    g0=V[0][:,0]; e0=E[0][0]
    def G(x,y,t):   # <u_y^* e^{-t(H-E0)} u_x>
        def up(z):
            v=np.zeros(S[1].D); ok=np.where(S[0].X[:,z]<c)[0]; v[S[1].o[np.searchsorted(S[1].k,S[0].key[ok]+S[0].w[z])]]=g0[ok]; return V[1].T@v
        return np.sum(up(x)*up(y)*np.exp(-t*(E[1]-e0)))
    return S,E,V,g0,e0,G
w1=w2=0; wc=0
for name,(n,B),c in (("ring4",ring(4),3),("ring5",ring(5),2)):
    for U in (.8,2,4,10):
        if c==2 and U<2: continue
        S,E,V,g0,e0,G=corr(n,B,c,U)
        for x,y in ((0,1),(0,2)):
            h=S[0].hop(x,y); 
            for t in (0.,.1,.4,1,2.5):
                a=V[0].T@(h@g0); D=np.sum(a**2*np.exp(-t*(E[0]-e0)))-a[0]**2; gt=G(x,x,t)*G(y,y,t); g=G(x,y,0); w1=max(w1,D/gt); wc=max(wc,D/gt/.5)
                a=V[0].T@(h@(h@g0)); D=np.sum(a**2*np.exp(-t*(E[0]-e0)))-a[0]**2; w2=max(w2,D/(16*gt*g*g+4*gt*gt))
print("D truncated/crossing pairings: degree 1: %.4f, degree 2: %.4f (<=1); control with half the right side: %.3f (>1)"%(w1,w2,wc),"mem %.0f"%mem(),flush=True)
# E. positive temperature inequality
w=-9;wn=-9
n,B=ring(4)
for U,c in ((.5,5),(3.,3)):
    secs=[Sec(4,c,N) for N in range(0,3*c-2)]
    for T in (.3,1.,2.):
        def gib(A,L_v=None):
            es=[];nn=[]
            for S in secs:
                H=S.H(B,A,U,1.).toarray(); mult=1 if S.X[0].sum()==0 else 2
                if L_v is None: e=np.linalg.eigvalsh(H); es.append((e,mult)); continue
                e,v=np.linalg.eigh(H); es.append((e,mult)); q=[]
                for sg in (0,1)[:mult]:
                    LL=L_v if sg==0 else None
                    q.append([np.real(np.sum((v.conj()*((S.quad(np.outer(u,u.conj())))@v)),axis=0)) for u in L_v.T])
                nn.append(np.array(q[0]))
            m0=min(e.min() for e,_ in es); Z=sum(k*np.exp(-(e-m0)/T).sum() for e,k in es)
            if L_v is None: return m0-T*np.log(Z)
            return m0-T*np.log(Z),sum(k*(q*np.exp(-(e-m0)/T)).sum(1) for (e,k),q in zip(es,nn))/Z
        F0=gib([0.]*4)
        for A in ([np.pi/4]*4,[.3]*4,[0.]*4):   # translation invariant: charge conjugation maps A to -A, p to -p
            l,v=lap(4,B,A); F,nj=gib(A,v)
            for tr in range(40):
                t=[rng.uniform(0,1.2,4),(np.arange(4)==tr%4)*rng.uniform(0,.05)][tr%2]
                gain=np.sum(l*t*(1-t/2)*nj); cost=np.sum(t*np.sqrt(l*(U/2+2*T*nj))); cq=np.sum(t*np.sqrt(l*U/2))
                if cost>1e-6: w=max(w,(gain-(F-F0))/cost); wn=max(wn,(gain-(F-F0))/cq)
print("E T>0: needed/allowed cost %.4f (<=1); control without the term T n: %.3f (>1)"%(w,wn),"mem %.0f"%mem(),flush=True)
wT=w
# F. gap for arbitrary gauge fields, r > 4 deg
w=9
for name,(n,B),deg,c in (("ring5",ring(5),2,2),("4x2",torus(4,2),3,1),("3x3",torus(3,3),4,1)):
    for f in (1.01,2):
        r=4*deg*f; U=2*r; a=deg/r; gap=U/4*(1+np.sqrt(1-4*a)); S0,S1=Sec(n,c,0),Sec(n,c,1); Sm=Sec(n,c,-1)
        for tr in range(5):
            A=rng.uniform(-np.pi,np.pi,len(B)); e=low(S0.H(B,A,U,1.),2); e1=min(low(S1.H(B,A,U,1.))[0],low(Sm.H(B,A,U,1.))[0]); w=min(w,(e1-e[0])/gap,(e[1]-e[0])/2/gap)
print("F gap/proved gap, arbitrary fields, smallest ratio %.3f (>=1)"%w)
ok=[max(worst.values())<=1, max(worst.values())>.5, not bad, max(BM)<=1, max(BM)>0, gm>=1, min(RR)>=1, w1<=1, w2<=1, wc>1, wT<=1, wn>1, w>=1]
print("conditions",[bool(x) for x in ok]); print("RESULT all conditions hold" if all(ok) else "FAILED"); sys.exit(0 if all(ok) else 1)
