# second-S: the half map in blocks of total spin (search only, no rigour): fusion basis, reduced word matrices, Lemma 1 by column
# generation, linear equation S(Z) = N.  Singlets +-1 (label 1,2 = up, down), weight RHO on closed legs, words = own labels of the open steps.
import sys,os,time,math; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.linalg as sl, scipy.optimize as so
from functools import lru_cache
import cert
from cert import Net,Words,RHO,PI,mirror
from smpo import rss,guard,rows_patch
@lru_cache(None)
def cg(j1,m1,j2,m2,j,m):                # Clebsch-Gordan, arguments = twice the spins
    if m1+m2!=m or not abs(j1-j2)<=j<=j1+j2 or (j1+j2+j)%2 or abs(m1)>j1 or abs(m2)>j2 or abs(m)>j or (j1+m1)%2 or (j2+m2)%2: return 0.
    f=lambda x: math.factorial(x//2); s=0.
    for k in range(0,(j1+j2-j)//2+1):
        a=[2*k,j1+j2-j-2*k,j1-m1-2*k,j2+m2-2*k,j-j2+m1+2*k,j-j1-m2+2*k]
        if min(a)<0: continue
        s+=(-1)**k/math.prod(f(x) for x in a)
    return s*math.sqrt((j+1)*f(j1+j2-j)*f(j1-j2+j)*f(-j1+j2+j)/f(j1+j2+j+2))*math.sqrt(f(j+m)*f(j-m)*f(j1-m1)*f(j1+m1)*f(j2-m2)*f(j2+m2))
def fusion(n):                          # basis of n legs: U[(j,m)] = (3^n strings of charge m in the order of legs(), paths)
    S={(0,0):np.ones((1,1))}            # full index over 3^k
    for k in range(n):
        T={}
        for (j,m),x in S.items(): pass
        js=sorted({j for j,m in S}); out={}
        for j in js:
            for (l,ds) in ((0,((0,0),)),(1,((1,1),(-1,2)))):
                for J in ({j} if l==0 else {j-1,j+1}):
                    if J<0: continue
                    for M in range(-J,J+1,2):
                        v=0.
                        for (dm,lab) in ds:
                            c=1. if l==0 else cg(j,M-dm,1,dm,J,M)
                            if c==0 or (j,M-dm) not in S: continue
                            e=np.zeros((3,1)); e[lab,0]=c; v=v+np.kron(S[(j,M-dm)],e)
                        out.setdefault((J,M),[]).append(v)
        S={k_:np.concatenate(v,1) for k_,v in out.items()}
    lab,_=cert.legs(n)
    return {(j,m):x[lab[m]] for (j,m),x in S.items()}
def multiplets(nl):                     # list per spin kappa (twice): vectors e[mu][q] in the 6^nl words
    one={0:[np.eye(6)[0]],1:[np.eye(6)[1]]}; spin=[{1:np.eye(6)[4],-1:np.eye(6)[5]},{1:np.eye(6)[3],-1:-np.eye(6)[2]}]
    st=[(0,{0:np.eye(6)[0]}),(0,{0:np.eye(6)[1]}),(1,spin[0]),(1,spin[1])]; cur=[(0,{0:np.ones(1)})]
    for _ in range(nl):
        new=[]
        for (j,v) in cur:
            for (l,w) in st:
                for J in range(abs(j-l),j+l+1,2):
                    d={M:sum(cg(j,a,l,M-a,J,M)*np.kron(v[a],w[M-a]) for a in v if M-a in w) for M in range(-J,J+1,2)}; new.append((J,d))
        cur=new
    out={}
    for J,d in cur: out.setdefault(J,[]).append(d)
    return out
class Pool:                             # tasks over forked processes; results are summed; one process: in line
    def __init__(s,p): s.p=p
    def sum(s,fn,tasks,shape,dt):       # fn(task, out) adds into out (dict of arrays)
        import multiprocessing as mp
        if s.p<=1:
            out={k:np.zeros(v,dt) for k,v in shape.items()}
            for t in tasks: fn(t,out)
            return out
        import mmap
        ctx=mp.get_context('fork'); keys=list(shape); cnt=ctx.Value('i',0); lk=[ctx.Lock() for _ in range(min(64,len(keys)))]; size=np.dtype(dt).itemsize
        maps=[mmap.mmap(-1,max(size*int(np.prod(shape[k])),1)) for k in keys]; res=[np.frombuffer(m,dt).reshape(shape[k]) for m,k in zip(maps,keys)]; ps=[]
        def work():
            class D(dict):
                def __missing__(q,k): q[k]=np.zeros(shape[k],dt); return q[k]
            out=D(); code=1
            try:
                while True:
                    with cnt.get_lock(): i=cnt.value; cnt.value+=1
                    if i>=len(tasks): break
                    fn(tasks[i],out)
                for i,k in enumerate(keys):
                    if k in out:
                        with lk[i%len(lk)]: res[i][...]+=out[k]
                code=0
            except BaseException:
                import traceback; traceback.print_exc()
            sys.stdout.flush(); sys.stderr.flush(); os._exit(code)
        sys.stdout.flush()
        for _ in range(min(s.p,len(tasks))): q=ctx.Process(target=work); q.start(); ps.append(q)
        bad=0
        for q in ps: q.join(); bad+=q.exitcode!=0
        if bad: raise SystemExit('RESULT worker failed, exit codes %s'%[q.exitcode for q in ps])
        return dict(zip(keys,res))      # views of the shared maps: later forks do not copy their page tables
class Red:
    def __init__(s,kind,hx,nA,procs=1,dt=np.float32,log=print):
        t0=time.time(); s.kind,s.hx=kind,hx; s.net=Net(kind,hx,nA); W=s.W=Words(s.net); s.n=n=s.net.n; s.nl=s.net.nl; s.dt=dt; s.pool=Pool(procs); s.log=log
        nu1=np.array([1,RHO,0,0,0,0]); s.nu=np.ones(1)
        for _ in range(s.nl): s.nu=np.kron(s.nu,nu1)
        s.UA,s.UB=fusion(nA),fusion(n-nA); s.mul=multiplets(s.nl); s.js=list(range(0,n+1)); s.cols={}
        for j in s.js:                  # columns (jA,jB)
            p=0; l=[]
            for jA in range(0,nA+1):
                for jB in range(0,n-nA+1):
                    if abs(jA-jB)<=j<=jA+jB and (jA+jB+j)%2==0: z=s.UA[(jA,jA)].shape[1]*s.UB[(jB,jB)].shape[1]; l.append((jA,jB,p,z)); p+=z
            s.cols[j]=l,p
        s.d={j:s.cols[j][1] for j in s.js}; log('  spins 2j: dimension',s.d,'words',{k:len(v) for k,v in s.mul.items()},'%.0fMB'%rss())
        s.H={j:s.basis(j,j) for j in s.js}
        s.pairs=[(k,mu,j,jp) for k,v in s.mul.items() for mu in range(len(v)) for j in s.js for jp in s.js if abs(j-jp)<=k<=j+jp and (j+jp+k)%2==0]
        N={j:s.H[j].T@W.mat(s.nu,j,j)@s.H[j] for j in s.js}; s.Ni={}
        for j,x in N.items(): e,v=np.linalg.eigh((x+x.T)/2); assert e[0]>0; s.Ni[j]=v/np.sqrt(e)@v.T
        s.Ns={j:np.linalg.inv(x) for j,x in s.Ni.items()}
        def one(t,out):
            k,mu,j,jp=t; e=s.mul[k][mu][j-jp]; out[t]+=(s.Ni[j]@(s.H[j].T@W.mat(e,j,jp)@s.H[jp])@s.Ni[jp]/cg(jp,jp,k,j-jp,j,j)).astype(dt)
        s.A=s.pool.sum(one,s.pairs,{t:(s.d[t[2]],s.d[t[3]]) for t in s.pairs},dt); del s.H; guard('red'); log('  reduced words: %d matrices, %.2f GB, %.0fs'%(len(s.A),sum(x.nbytes for x in s.A.values())/1e9,time.time()-t0),flush=True)
        s.w={j:j+1 for j in s.js}; s.P=None; s.napp=0
    def basis(s,j,m):                   # orthonormal vectors of spin j/2, 2S_z = m, order of the sector m of Words
        U=np.zeros((s.W.dim[m],s.d[j]))
        for (a,b,p,(x,y)) in s.W.blk[m]:
            for (jA,jB,q,z) in s.cols[j][0]:
                c=cg(jA,a,jB,b,j,m)
                if c!=0: U[p:p+x*y,q:q+z]=c*np.kron(s.UA[(jA,a)],s.UB[(jB,b)])
        return U
    def reduce(s,M): return {k:np.array([[e[k]@M@f[k] for f in v] for e in v]) for k,v in s.mul.items()}
    def expand(s,G):                    # invariant matrix on the words with the given blocks (sum over q, divided by 2kappa+1)
        M=np.zeros((6**s.nl,)*2)
        for k,v in s.mul.items():
            for q in range(-k,k+1,2): E=np.array([e[q] for e in v]).T; M+=E@G[k]@E.T/(k+1)
        return M
    def dot(s,P,Q): return sum(s.w[j]*float(np.vdot(P[j].astype(np.float64) if P[j].size<1e5 else P[j],Q[j])) for j in P)
    def prepare(s,M,cut=1e-9):          # combinations V_rho of the words that diagonalise M
        R=s.reduce(M); tasks=[]; s.V={}; mats={}
        for k,x in R.items():
            e,v=np.linalg.eigh((x+x.T)/2)
            for a in range(len(e)):
                if abs(e[a])<cut*max(abs(y).max() for y in R.values()): continue
                for j in s.js:
                    for jp in s.js:
                        if (k,0,j,jp) in s.A: tasks.append((k,a,j,jp)); mats[(k,a,j,jp)]=(e[a],v[:,a])
        s.mats=mats; s.tasks=sorted(tasks,key=lambda t:-s.d[t[2]]*s.d[t[3]]*(s.d[t[2]]+s.d[t[3]]))
        if s.pool.p>1:
            def one(t,out):
                k,a,j,jp=t; v=mats[t][1]; o=out[t]
                for mu in range(len(v)): o+=np.array(v[mu],s.dt)*s.A[(k,mu,j,jp)]
            s.V=s.pool.sum(one,s.tasks,{t:(s.d[t[2]],s.d[t[3]]) for t in s.tasks},s.dt)
        else: s.V=None
    def vmat(s,t):
        if s.V is not None: return s.V[t]
        k,a,j,jp=t; v=s.mats[t][1]; return np.tensordot(v.astype(s.dt),np.array([s.A[(k,mu,j,jp)] for mu in range(len(v))]),1)
    def ap(s,P):
        s.napp+=1
        def one(t,out): k,a,j,jp=t; V=s.vmat(t); out[j]+=np.array(s.mats[t][0],s.dt)*((V@P[jp])@V.T)
        o=s.pool.sum(one,s.tasks,{j:(s.d[j],)*2 for j in s.js},s.dt); return {j:(x+x.T)/2 for j,x in o.items()}
    def gamma(s,P):
        keys=[(k,j,jp) for k in s.mul for j in s.js for jp in s.js if (k,0,j,jp) in s.A]
        def one(t,out):
            k,j,jp=t; n=len(s.mul[k]); L=np.array([((P[j]@s.A[(k,mu,j,jp)])@P[jp]).ravel() for mu in range(n)]) if s.d[j]*s.d[jp]*n<3e7 else None
            if L is not None: out[k]+=s.w[j]*(L@np.array([s.A[(k,mu,j,jp)].ravel() for mu in range(n)]).T).astype(np.float64)
            else:
                for mu in range(n):
                    x=(P[j]@s.A[(k,mu,j,jp)])@P[jp]; out[k][mu]+=s.w[j]*np.array([float(np.vdot(x,s.A[(k,nu,j,jp)])) for nu in range(n)])
        g=s.pool.sum(one,sorted(keys,key=lambda t:-s.d[t[1]]*s.d[t[2]]*len(s.mul[t[0]])),{k:(len(v),)*2 for k,v in s.mul.items()},np.float64); G=s.expand({k:(x+x.T)/2 for k,x in g.items()}); return G/(s.nu@G@s.nu)
    def lowest(s,W,its=25,tol=1e-6):    # lowest eigenvalue of P -> sum W A P A (A normalised), conjugate gradients in the 3-dim space
        s.prepare(W); lin=lambda c,x:{j:sum(np.array(a,s.dt)*y[j] for a,y in zip(c,x)) for j in x[0]}; P=s.P or {j:np.eye(s.d[j],dtype=s.dt) for j in s.js}; P=lin([1/math.sqrt(s.dot(P,P))],[P]); E=s.ap(P); p=None; old=9.
        for it in range(its):
            lam=s.dot(P,E); g=lin([1,-lam],[E,P]); gn=math.sqrt(s.dot(g,g))
            if gn<tol or (it>4 and abs(old-lam)<float(os.environ.get('LTOL','2e-7'))): break
            old=lam; g=lin([1/gn],[g]); Eg=s.ap(g); X=[(P,E),(g,Eg)]+([p] if p else []); A=np.array([[s.dot(a[0],b[1]) for b in X] for a in X]); B=np.array([[s.dot(a[0],b[0]) for b in X] for a in X]); D=np.sqrt(np.diag(B)); A=(A+A.T)/2/np.outer(D,D); B=(B+B.T)/2/np.outer(D,D)
            try: ev,v=sl.eigh(A,B)
            except Exception: ev,v=sl.eigh(A[:2,:2],B[:2,:2]); X=X[:2]; D=D[:2]
            c=v[:,0]/D; P2=lin(c,[x[0] for x in X]); E2=lin(c,[x[1] for x in X]); p=(lin(c[1:],[x[0] for x in X[1:]]),lin(c[1:],[x[1] for x in X[1:]])); f=1/math.sqrt(s.dot(p[0],p[0])+1e-300); p=(lin([f],[p[0]]),lin([f],[p[1]])); f=1/math.sqrt(s.dot(P2,P2)); P,E=lin([f],[P2]),lin([f],[E2])
        if sum(float(np.trace(x)) for x in P.values())<0: P=lin([-1.],[P])
        s.P=P; return lam,P,it
    def solve(s,W,Z=None,its=60,tol=.05,log=None):  # S(Z) = 1 (normalised), conjugate gradients; stops when the residual is small in the norm of matrices
        s.prepare(W); lin=lambda c,x:{j:sum(np.array(a,s.dt)*y[j] for a,y in zip(c,x)) for j in x[0]}; one={j:np.eye(s.d[j],dtype=s.dt) for j in s.js}
        if Z is None: Z=lin([0.],[one]); g=dict(one)
        else: E=s.ap(Z); c=s.dot(one,Z)/s.dot(Z,E); Z=lin([c],[Z]); g=lin([1.,-c],[one,E])
        p=g; rr=s.dot(g,g)
        for it in range(its):
            E=s.ap(p); al=rr/s.dot(p,E)
            if al<=0:
                if log: log('  the form is not positive: no Z')
                return {j:-one[j] for j in s.js},9.
            Z=lin([1.,al],[Z,p]); g=lin([1.,-al],[g,E]); r2=s.dot(g,g); p=lin([1.,r2/rr],[g,p]); rr=r2
            if it%4==3 or it==its-1:
                top=max(float(sl.eigvalsh(x.astype(np.float64),subset_by_index=[len(x)-1,len(x)-1])[0]) for x in g.values()); low=min(float(sl.eigvalsh(x.astype(np.float64),subset_by_index=[0,0])[0]) for x in Z.values())
                if log: log('      step %d residual: largest eigenvalue %.3f  smallest eigenvalue of Z %.2f  applications %d'%(it+1,top,low,s.napp),flush=True)
                if top<tol*10 and top<.6 and low>0: break
        return Z,top
    def zsector(s,Z,m):                 # dense block 2S_z = m of N^-1/2 Z N^-1/2 in the order of Words
        out=np.zeros((s.W.dim[m],)*2)
        for j in s.js:
            if j>=abs(m) and (j-m)%2==0: U=s.basis(j,m); X=s.Ni[j]@Z[j].astype(np.float64)@s.Ni[j]; out+=U@((X+X.T)/2)@U.T
        return out
def FW(GU,GL,C,nu,reg=1e-9):
    mU,mL=GU@nu,GL@nu; cU,cL=GU-np.outer(mU,mU),GL-np.outer(mL,mL)
    def root(G): e,v=np.linalg.eigh((G+G.T)/2); e=np.maximum(e,0)+reg; return (v*np.sqrt(e))@v.T,(v/np.sqrt(e))@v.T
    a,ai=root(cU); b,bi=root(cL); u,sv,v=np.linalg.svd(a@C@b); MU=ai@(u*sv)@u.T@ai; ML=bi@(v.T*sv)@v@bi; F=mU@C@mL-sv.sum(); TU=np.eye(len(nu))-np.outer(nu,mU); TL=np.eye(len(nu))-np.outer(nu,mL); cc=mU@C@mL
    return F,(TU@MU@TU.T,C@mL-.5*cc*nu),(TL@ML@TL.T,C.T@mU-.5*cc*nu)
class Lemma1:
    def __init__(s,H,sgn): s.H,s.sgn=H,sgn; s.S=mirror(H.nl); s.G=[]; s.x=None; s.nu=H.nu; s.ml=lambda g:g*np.outer(s.S,s.S)
    def C(s,t):
        T=np.outer([1,RHO,0,0,0,0],[1,RHO,0,0,0,0]); X=(t+s.sgn)*T-s.sgn*2*RHO*PI
        for _ in range(s.H.nl-1): X=np.kron(X,PI)
        return X
    def inv(s,M): return s.H.expand({k:x*(k+1) for k,x in s.H.reduce(M).items()})     # projection on invariant matrices (k+1 = 2 kappa + 1)
    def parts(s,g,t,reg=1e-9):          # M, l, W at the mixture g
        F,(MU,lU),(ML,lL)=FW(g,s.ml(g),s.C(t),s.nu,reg); M=s.inv((MU+s.ml(ML))/2); l=(lU+s.S*lL)/2; l=s.inv(np.outer(l,s.nu))@s.nu/(s.nu@s.nu); return F,M,l,-.5*M+.5*(np.outer(l,s.nu)+np.outer(s.nu,l))
    def mast(s,t,x0):
        n=len(s.G); A=np.array(s.G)
        def f(x): F,M,l,W=s.parts(np.tensordot(x,A,1),t); return F*1e3,np.tensordot(A,W,2)*2e3
        z=so.minimize(f,x0,jac=True,bounds=[(0,1)]*n,constraints=[{'type':'eq','fun':lambda x:x.sum()-1,'jac':lambda x:np.ones(n)}],method='SLSQP',options=dict(maxiter=60,ftol=1e-8)); x=np.maximum(z.x,0); return x/x.sum()
    def value(s,t,rounds,gap,log,budget=1e9,save=None):
        H=s.H; t0=time.time()
        if not s.G: s.G=[H.gamma({j:np.eye(H.d[j],dtype=H.dt) for j in H.js})]; s.x=np.ones(1)
        for rd in range(rounds):
            for _ in range(4):
                s.x=s.mast(t,s.x); g=np.tensordot(s.x,np.array(s.G),1); f=lambda t_: FW(g,s.ml(g),s.C(t_),s.nu)[0]; t2=so.brentq(f,t-.5,t+.8,xtol=1e-10); d=abs(t2-t); t=t2
                if d<1e-7: break
            F,M,l,W=s.parts(g,t); lam,P,it=H.lowest(W,its=getattr(H,'its',25)); log('   round %d  inner value of t %.6f  lowest sum %.2e  steps %d  atoms %d  %.0fs %.0fMB'%(rd,t,2*lam,it,len(s.G),time.time()-t0,rss()),flush=True)
            if save: np.savez(open(save,'wb'),t=t,sgn=s.sgn,G=np.array(s.G),x=s.x,lam=lam)
            if 2*lam>-gap or time.time()-t0>budget: break
            s.G.append(H.gamma(P)); s.x=np.r_[s.x*.9,.1]
        s.t=t; s.lam=2*lam; return t
    def candidate(s,t,eps=1e-6):        # exact-structure M (mu, v by charge and parity), l
        from exactsym import exact    # 30 Dec 2026, 16:4x: exact invariance also under the exchange of the layers
        s.x=s.mast(t,s.x); g=np.tensordot(s.x,np.array(s.G),1); F,M,l,W=s.parts(g,t); nl=s.H.nl; mu,v,l,qq,_,_=exact(M,l,nl,eps); mu=np.maximum(mu,eps*.5); v=v.T; M=M+eps*np.eye(len(M))
        W=-.5*M+.5*(np.outer(l,s.nu)+np.outer(s.nu,l)); return dict(sgn=s.sgn,t=t,mu=np.array(mu),v=np.array(v).T,l=l,q=np.array(qq)),W
if __name__=='__main__':                # value test:  red.py KIND:ROWS nA
    k,rw=sys.argv[1].split(':'); hx=None if rw=='3' else rows_patch(int(rw)); H=Red(k,hx,int(sys.argv[2])); r_={}
    for sg in (1,-1): H.P=None; L=Lemma1(H,sg); r_[sg]=L.value(.05 if sg>0 else 0.,12,2e-5,print)
    print('LEMMA1 %s E/T [%.6f, %.6f] f %.6f'%(sys.argv[1],-r_[-1],r_[1],1-(1-r_[-1])/(1+r_[1])))
