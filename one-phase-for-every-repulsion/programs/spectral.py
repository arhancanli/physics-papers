# spectral.py make PLAN OUT [BLOCK ...]: program A for the paper. Writes one line per cell (format: see OUT) and a RESULT line.
# Method: eigenvalues of all symmetry blocks (fermions WITH signs) from LAPACK with residual bounds; trial vectors on 2L cells; the rule in ball arithmetic.
# PLAN: one block per line:  L b | U values | r values   (L cells, inverse temperature b; strong hopping 1, weak hopping r). Cells = rectangles between neighbouring values.
import sys,math,time,multiprocessing,itertools,resource,numpy as np,scipy.sparse as sp,scipy.linalg as sl
from flint import arb,ctx
ctx.prec=80; EPS=2.3e-16; SLACK=1e-4      # every trial energy is raised by SLACK/b before it is used
def words(L,N): return [sum(1<<i for i in c) for c in itertools.combinations(range(L),N)]
# ---------------- one species with N particles on L sites: hopping with Jordan-Wigner signs; closing sign of the electrons = e*(+1 for odd N, -1 for even N), so that the spin picture has the sign e=(-1)^tw
def species(L,N,tw):
    st=words(L,N); ix={s:i for i,s in enumerate(st)}; M=[([],[],[]),([],[],[])]
    for a,s in enumerate(st):
        for i in range(L):
            j=(i+1)%L
            for u,v in ((i,j),(j,i)):
                if s>>u&1 and not s>>v&1:
                    lo,hi=min(u,v),max(u,v); g=(-1)**bin((s>>(lo+1))&((1<<(hi-lo-1))-1)).count('1')
                    if i==L-1: g*=(1 if N%2 else -1)*(-1)**tw
                    R,C,V=M[i%2]; R.append(ix[s^(1<<u)^(1<<v)]); C.append(a); V.append(-float(g))
    return st,ix,[sp.csr_matrix((V,(R,C)),shape=(len(st),)*2) for R,C,V in M]
def site_map(L,st,ix,f):
    im=np.empty(len(st),int); sg=np.empty(len(st))
    for a,s in enumerate(st):
        q=[f(i) for i in range(L) if s>>i&1]; pos=[p for p,_ in q]; g=1
        for _,e in q: g*=e
        g*=(-1)**sum(1 for x in range(len(pos)) for y in range(x) if pos[y]>pos[x]); im[a]=ix[sum(1<<p for p in pos)]; sg[a]=g
    return im,sg
def blocks(m,tw):                # yields (Hs,Hw,Nd) dense in an orthonormal symmetric basis, multiplicity
    L=2*m; I=lambda n:sp.identity(n,format='csr'); tot=0; S0={N:species(L,N,tw[0]) for N in range(L+1)}; S1=S0 if tw[0]==tw[1] else {N:species(L,N,tw[1]) for N in range(L+1)}
    for nu in range(L+1):
        for nd in range(L+1):
            im={(nu,nd),(L-nu,L-nd)}|({(nd,nu),(L-nd,L-nu)} if tw[0]==tw[1] else set())
            if min(im)!=(nu,nd): continue
            su,iu,(su0,su1)=S0[nu]; sd,idn,(sd0,sd1)=S1[nd]; da,db=len(su),len(sd); d=da*db; tot+=len(im)*d
            Hs=(sp.kron(su0,I(db))+sp.kron(I(da),sd0)).tocsr(); Hw=(sp.kron(su1,I(db))+sp.kron(I(da),sd1)).tocsr(); Nd=np.array([L-bin(a^b).count('1') for a in su for b in sd],float); cand=[]
            def add(pu,gu,pd,gd): cand.append(((pu[:,None]*db+pd[None,:]).ravel(),(gu[:,None]*gd[None,:]).ravel()))
            eu=(1 if nu%2 else -1)*(-1)**tw[0]; ed=(1 if nd%2 else -1)*(-1)**tw[1]; h=L//2; add(*site_map(L,su,iu,lambda i:(L-1-i,1)),*site_map(L,sd,idn,lambda i:(L-1-i,1)))
            if m%2==0: add(*site_map(L,su,iu,lambda i:((i+h)%L,1 if i<h else eu)),*site_map(L,sd,idn,lambda i:((i+h)%L,1 if i<h else ed)))
            if nu==nd and tw[0]==tw[1]: a=np.arange(d); cand.append(((a%db)*db+a//db,np.ones(d)))
            P=[]
            for p,g in cand:     # keep only involutions that commute exactly with both hoppings, with Nd and with one another
                Q=sp.csr_matrix((g,(p,np.arange(d))),shape=(d,d))
                if abs(Q@Q-I(d)).nnz==0 and all(abs(Q@X-X@Q).nnz==0 for X in [Hs,Hw]+P) and np.array_equal(Nd[p],Nd): P.append(Q)
            got=0
            for chi in itertools.product((1,-1),repeat=len(P)):
                Pr=I(d)
                for Q,c in zip(P,chi): Pr=Pr@(I(d)+c*Q)
                Pr=Pr.tocsc(); Pr.eliminate_zeros(); first=np.array([Pr.indices[Pr.indptr[j]:Pr.indptr[j+1]].min() if Pr.indptr[j+1]>Pr.indptr[j] else -1 for j in range(d)]); keep=np.nonzero(first==np.arange(d))[0]
                if len(keep)==0: continue
                B=Pr[:,keep]; B=B@sp.diags(1/np.sqrt(np.asarray(B.multiply(B).sum(0)).ravel())); got+=len(keep)
                yield (B.T@Hs@B).toarray(),(B.T@Hw@B).toarray(),np.asarray(B.multiply(B).T@Nd).ravel(),len(im)
            assert got==d
    assert tot==4**L
def ln_sum(m,nodes,beta):        # upper bounds of ln Z'(b), ln Z'(2b), ln Z'_ev(b) for all nodes
    Z={}
    for tw in ((0,0),(1,1),(1,0)):
        ac=np.zeros((len(nodes),2)); rf=np.full((len(nodes),2),-np.inf)
        for Hs,Hw,Nd,mu in blocks(m,tw):
            k=len(Nd); u=EPS; D=np.arange(k)
            for i,(U,r) in enumerate(nodes):
                H=Hs+r*Hw; H[D,D]+=U/2*Nd; e,V=sl.eigh(H,driver='evd',check_finite=False) if k>1 else (H[0].copy(),np.ones((1,1)))
                nn=np.abs(H).sum(1).max()*(1+1e-12); s=math.sqrt(k); R=np.linalg.norm(H@V-V*e)+8*(k+20)*u*nn*s; G=np.linalg.norm(V.T@V-np.eye(k))+8*(k+20)*u*s; assert G<1e-6; dl=2*(R+2.2*G*nn)     # |eigenvalue - e| <= dl
                for j,b in enumerate((beta,2*beta)):
                    t=-b*e+b*dl; x=max(rf[i,j],t.max()); ac[i,j]=(ac[i,j]*math.exp(rf[i,j]-x)*(1+1e-14) if np.isfinite(rf[i,j]) else 0.)+mu*np.exp(t-x).sum()*(1+1e-11); rf[i,j]=x
        Z[tw]=rf+np.log(ac)+1e-9          # 1e-9: rounding of exp, log and of the sums
    a=Z[(0,0)][:,0]; ev=a+np.log((1+np.exp(Z[(1,1)][:,0]-a)+2*np.exp(Z[(1,0)][:,0]-a))/4)+1e-9
    return a,Z[(0,0)][:,1],ev
# ---------------- trial vectors on L=4m sites, half filling, all symmetries; psi(a,b) = X[class(a), g b]
class Ring:
    def __init__(s,L):
        s.L=L; N=L//2; st=words(L,N); s.st=np.array(st); ix=np.full(1<<L,-1,np.int32); ix[s.st]=np.arange(len(st)); F=(1<<L)-1; d=len(st); w=s.st; mir=np.zeros_like(w)
        for i in range(L): mir|=((w>>i)&1)<<(L-1-i)
        G=[]
        for base in (w,mir):
            for fl in (0,F):
                x=base^fl
                for k in range(L//2): G.append(ix[x].astype(np.int32)); x=((x<<2)|(x>>(L-2)))&F
        s.G=np.array(G); mn=s.G.min(0); s.gel=s.G.argmin(0); s.rep=np.nonzero(mn==np.arange(d))[0]; lab=np.full(d,-1); lab[s.rep]=np.arange(len(s.rep)); s.cls=lab[mn]; s.size=np.bincount(s.cls).astype(float); R=[[],[]];C=[[],[]]
        s.fix=[(A,s.G[s.G[:,a]==a].min(0)) for A,a in enumerate(s.rep) if (s.G[:,a]==a).sum()>1]      # words fixed by a symmetry h: X[A][b] must equal X[A][h b] EXACTLY, otherwise X is no vector; enforced at the end
        for i in range(L):
            j=(i+1)%L; f=np.nonzero(((w>>i)^(w>>j))&1)[0]; t=ix[w[f]^(1<<i)^(1<<j)]; R[i%2].append(t); C[i%2].append(f)
        s.S=[sp.csr_matrix((np.ones(sum(map(len,R[p])),np.float32),(np.concatenate(R[p]),np.concatenate(C[p]))),shape=(d,d)) for p in (0,1)]
        s.up=[[s.S[p].indices[s.S[p].indptr[a]:s.S[p].indptr[a+1]] for p in (0,1)] for a in s.rep]; s.pc=np.array([bin(i).count('1') for i in range(4096)],np.int8); s.d=d
    def nd(s,A): x=s.st^s.st[s.rep[A]]; return s.L-(s.pc[x&0xfff]+s.pc[x>>12]).astype(np.float32)
    def row(s,X,A,p,dt=np.float32):       # hops of kind p of both species into row A
        y=(s.S[p].astype(dt)@X[A].astype(dt))
        for a in s.up[A][p]: y+=X[s.cls[a]][s.G[s.gel[a]]]
        return y
    def apply(s,X,U,r):
        Y=np.empty_like(X)
        for A in range(len(s.rep)): Y[A]=-s.row(X,A,0)-np.float32(r)*s.row(X,A,1)+np.float32(U/2)*s.nd(A)*X[A]
        return Y
    def dot(s,X,Y): return float(np.dot(s.size,np.einsum('ij,ij->i',X,Y,dtype=np.float64)))
    def start(s): return np.stack([np.exp(-.5*s.nd(A)) for A in range(len(s.rep))]).astype(np.float32)
    def solve(s,X,U,r,tol,mx=200):        # preconditioned three-term descent; only the final vector counts
        HX=s.apply(X,U,r); P=HP=None; eo=1e9; few=0
        for it in range(mx):
            n=s.dot(X,X); E=s.dot(X,HX)/n; few=few+1 if eo-E<tol else 0
            if few>=3: break
            eo=E; W=np.empty_like(X)
            for A in range(len(s.rep)): W[A]=(HX[A]-np.float32(E)*X[A])/(np.float32(U/2)*s.nd(A)+np.float32(1.5))
            HW=s.apply(W,U,r); B=[X,W]+([P] if P is not None else []); HB=[HX,HW]+([HP] if P is not None else [])
            g=np.array([[s.dot(a,b) for b in B] for a in B]); h=np.array([[s.dot(a,b) for b in HB] for a in B]); h=(h+h.T)/2; q=1/np.sqrt(np.diag(g)); e,v=np.linalg.eigh(g*np.outer(q,q)); T=(q[:,None]*v)[:,e>1e-7]/np.sqrt(e[e>1e-7]); e,v=np.linalg.eigh(T.T@h@T); c=(T@v[:,0]).astype(np.float32)
            del B,HB; W*=c[1]; HW*=c[1]
            if P is None: P,HP=W,HW
            else: P*=c[2]; P+=W; HP*=c[2]; HP+=HW
            del W,HW; X=X if it else X.copy(); HX*=c[0]; HX+=HP; X*=c[0]; X+=P
        s.it=it; X=np.abs(X)
        for A,c in s.fix: X[A]=X[A][c]
        return X
    def energy(s,X):                      # lower bounds of the strong and weak hops, upper bound of Nd in the normalised vector; all terms are >= 0, sums of at most 4e7 terms in double precision
        t=[0.]*4
        for A,z in enumerate(s.size):
            x=X[A].astype(float)
            for p in (0,1): t[p]+=z*float(np.dot(x,s.row(X,A,p,np.float64)))
            t[2]+=z*float(np.dot(x*x,s.nd(A))); t[3]+=z*float(np.dot(x,x))
        return t[0]/t[3]*(1-2e-8),t[1]/t[3]*(1-2e-8),t[2]/t[3]*(1+2e-8)
# ---------------- the rule (Sections 4 and 7 of the paper), ball arithmetic
def up(x): return arb(x.upper()) if isinstance(x,arb) else arb(x)
def lo(x): return arb(x.lower())
def need(c):
    if not c: raise ValueError
def f(u): need(u<arb('0.6')); return up(u*u/(2*(1-u)**2))
def floor_(T,rho,b): need(T>arb('0.5')); y=(2*lo(T)-1).sqrt(); w=lo((1+y)/2); w=w if w<1 else arb(1)-arb('1e-22'); return lo(((w/(1-w)).log()-((1+rho)/((1-rho)*w)).log()/2)/b)
def rule(x,y,W,b,L):             # floor G for every ring of N >= 2L cells
    x,y,W,b=arb(x),arb(y),arb(W),arb(b); need(W>=arb('0.5') and W<=1 and x>arb('-0.69')); p=up(1-y.exp()); need(p<arb('0.5')); pp=f(p); rho=up(pp/(1-pp)); D=lambda nu:(W**nu+(1-W)**nu if W<1 else arb(1)); g=None
    for N in range(2*L,4*L+1):
        nu=arb(N)/L; h=floor_(lo((1-pp)**(nu/2)*(nu*x).exp()/D(nu)**2*(1-rho)),rho,b); g=h if g is None or h<g else g
    v=up(1-(1-pp)*(4*x).exp()/D(arb(4))**2); q=f(v if v>0 else arb(0)); p=pp; b=2*b
    for j in range(80):
        m=p if p>q else q
        if m<arb('1e-9'): h=lo(((1/(5*m)-1).log()-arb('0.001'))/b) if m>arb('1e-60') else g; return float((h if h<g else g).lower())*(1-1e-12)
        p1=f(up(1-(1-q)*(1-p)**2)); q1=f(up(1-(1-p1)*(1-q)**2)); r=up(p/(1-p)); r1=up(p1/(1-p1)); h=floor_(lo(((1-q)/(1+r1))**2*(1-r1)/(1+r*r)**2),r1,b); g=h if h<g else g; p,q,b=p1,q1,2*b
    raise ValueError
def corner_rule(L,b,U,r,h,a,c,g):  # four corners in the order (U1,r1),(U1,r2),(U2,r1),(U2,r2); everything from the stored decimal numbers, in balls
    X=[];Y=[];V=[]
    for k in range(4):
        E=-arb(h[0])-arb(r[k%2])*arb(h[1])+arb(U[k//2])/2*arb(h[2])+arb(SLACK)/arb(b); X.append((-arb(b)*E-2*arb(a[k])).lower()); Y.append((-2*arb(b)*E-2*arb(c[k])).lower()); V.append((arb(g[k])-arb(a[k])).exp().upper())
    x=min(X,key=float);y=min(Y,key=float);W=max(V,key=float); W=arb(1) if W>=1 else W; return float(x),float(y),float(W),rule(x,y,W,b,L)
def parse(fn):
    out=[]
    for l in open(fn):
        if l.strip() and l[0]!='#': a,b,c=l.split('|'); m,be=a.split(); out.append((int(m),float(be),[float(z) for z in b.split()],[float(z) for z in c.split()]))
    return out
def apart(*z):                   # large blocks in a child process that ends, so that its memory comes back
    with multiprocessing.get_context('fork').Pool(1) as P: return P.apply(ln_sum,z)
def run(bk,F):
    m,be,Us,rs=bk; t=time.time(); nodes=[(U,r) for U in Us for r in rs]; a,c,e=ln_sum(m,nodes,be) if m<4 else apart(m,nodes,be); t1=time.time()-t; k=len(rs); R=Ring(4*m); X=None; res=[]; bad=0; ru=lambda z:float('%.8f'%(z+1e-8)); a,c,e=[[ru(z) for z in q] for q in (a,c,e)]
    for i in range(len(Us)-1):
        for j in range(k-1):
            X=R.solve(R.start() if X is None else X,(Us[i]+Us[i+1])/2,(rs[j]+rs[j+1])/2,5e-6/be); hs,hw,nd=R.energy(X); h=(float('%.10f'%(hs-1e-10)),float('%.10f'%(hw-1e-10)),float('%.12f'%(nd+1e-12))); q=[i*k+j,i*k+j+1,i*k+k+j,i*k+k+j+1]; C=[[z[n] for n in q] for z in (a,c,e)]; x=y=W=0.
            try: x,y,W,g=corner_rule(m,be,Us[i:i+2],rs[j:j+2],h,*C)
            except ValueError: g=0.; bad+=1; print(f"NOT closed L {m} b {be} U {Us[i]} {Us[i+1]} r {rs[j]} {rs[j+1]} E {-h[0]-rs[j]*h[1]+Us[i]/2*h[2]:.5f} p(b) {1-math.exp(min(0,be*(h[0]+rs[j]*h[1]-Us[i]/2*h[2])-2*C[0][0])):.4f}",flush=True)
            g=float('%.6g'%(g*(1-1e-5))); res.append((rs[j],x,y,W,g)); F.write(' '.join([str(m),repr(be)]+[repr(z) for z in (*Us[i:i+2],*rs[j:j+2],*h,*C[0],*C[1],*C[2],g)])+'\n')
    F.flush(); mem=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
    print(f"BLOCK L {m} b {be} U {Us[0]} {Us[-1]} r {rs[0]} {rs[-1]} cells {len(res)} not closed {bad} floor {min(z[4] for z in res):.5g}; by strip "+' '.join('%.3g'%min(z[4] for z in res if z[0]==r) for r in rs[:-1])+f" worst p(b) {1-math.exp(min(z[1] for z in res)):.3f} p(2b) {1-math.exp(min(z[2] for z in res)):.3f} W {max(z[3] for z in res):.3f} traces {t1:.0f} s all {time.time()-t:.0f} s peak {mem:.0f} MB",flush=True); return bad,len(res)
if __name__=='__main__':
    P=parse(sys.argv[2]); sel=[int(z) for z in sys.argv[4:]] or list(range(len(P)))
    with open(sys.argv[3],'w') as F:
        F.write('# L b U1 U2 r1 r2 | strong hops, weak hops, Nd of the trial vector | ln Z\'(b) at (U1,r1) (U1,r2) (U2,r1) (U2,r2) | ln Z\'(2b) | ln Z\'_ev(b) | floor G for n >= 2L\n'); o=[run(P[i],F) for i in sel]
    bad=sum(z[0] for z in o); print('RESULT spectral blocks',len(sel),'cells',sum(z[1] for z in o),'not closed',bad,'FAIL' if bad or not sum(z[1] for z in o) else 'OK')
