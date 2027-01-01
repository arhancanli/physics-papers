# second-S: Lemma 1 (one positive matrix per half) as a convex problem in the word moments, solved by column generation.
# K = tT - s E (s=+1 upper end, -1 lower end) = sum C_kl A_k x B_l, words = own labels of the open steps (6 per step).
import sys,os,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from smpo import *
import scipy.linalg as sl, scipy.optimize as so
nu1=np.array([1,r,0,0,0,0.]); PI=np.zeros((6,6))
for a,b in ((0,1),(1,0),(2,4),(3,5),(4,2),(5,3)): PI[a,b]=1
def kron(*x):
    y=np.ones((1,1))
    for z in x: y=np.kron(y,z)
    return y
def coeff(nl):                          # (C_T, C_E), nl = number of open steps on the line
    rest=[PI]*(nl-1); T=np.outer(nu1,nu1); return kron(T,*rest),kron(2*r*PI-T,*rest)
def nuv(nl):
    v=np.ones(1)
    for _ in range(nl): v=np.kron(v,nu1)
    return v
# ---- average over the rotations (binary icosahedral group, exact for spins < 6)
def su2_avg(nl):
    p=(1+5**.5)/2; qs=set()
    import itertools
    for i in range(4):
        for s_ in (1,-1): v=[0]*4; v[i]=s_; qs.add(tuple(map(float,v)))
    for s_ in itertools.product((.5,-.5),repeat=4): qs.add(s_)
    base=[p/2,.5,1/p/2,0]
    for perm in itertools.permutations(range(4)):
        inv=sum(1 for i in range(4) for j in range(i) if perm[j]>perm[i])
        if inv%2: continue
        for s_ in itertools.product((1,-1),repeat=3):
            v=[0]*4
            for i in range(4): v[perm[i]]=base[i]*(s_[i] if i<3 else 1)
            qs.add(tuple(round(x,14) for x in v))
    qs=[np.array(q) for q in qs]; assert len(qs)==120,len(qs)
    R=[]
    for a,b,c,d in qs:
        g=np.array([[a+1j*d,c+1j*b],[-c+1j*b,a-1j*d]]); M=np.zeros((6,6),complex); M[0,0]=M[1,1]=1; M[2:4,2:4]=g; M[4:6,4:6]=g.conj()
        R.append(kron(*[M]*nl))
    def avg(G):
        out=np.zeros_like(G,dtype=complex)
        for M in R: out+=M@G@M.conj().T
        return (out/len(R)).real
    return avg
def mirror(nl):                         # B_l = phase_l x (diagonal unitary) A_l: signs of the words of the mirrored half
    p1=np.array([1,1,-1j,-1j,1j,1j]); p=np.ones(1,complex); h=np.zeros(1,int); h1=np.array([0,0,1,1,1,1])
    for _ in range(nl): p=np.kron(p,p1); h=(h[:,None]+h1[None]).ravel()
    s=np.where(h%2==0,p,p/1j); assert abs(s.imag).max()<1e-14; return s.real
class Half:                             # dense blocks of 2S_z
    def __init__(s,kind,half,hexes=None,tol=1e-12,dt=np.float64):
        s.dt=dt
        W,Q,ln,legs=build(kind,True,hexes,tol=tol,verbose=True,half=half); s.n=len(W); s.qk=-Q[-1]*0+Q[-1]; s.nw=len(Q[-1])
        s.nl=int(round(math.log(s.nw)/math.log(6))); s.nu=nuv(s.nl)
        # sectors by recursion: state (m_out,m_in) -> (out,in,bond of charge m_out-m_in)
        M={(0,0):np.ones((1,1,1),dtype=dt)}; dim={0:1}; est=0
        for kk,x in enumerate(W):
            nd={}; off={}
            for m in sorted(dim):
                for i in range(3): off[(m+int(m2[i]),m,i)]=nd.get(m+int(m2[i]),0); nd[m+int(m2[i])]=nd.get(m+int(m2[i]),0)+dim[m]
            qa,qb=Q[kk],Q[kk+1]; Ib={q:np.where(qb==q)[0] for q in np.unique(qb)}; Ia={q:np.where(qa==q)[0] for q in np.unique(qa)}; N={}
            for (mo,mi),y in M.items():
                for i in range(3):
                    for j in range(3):
                        o,n_=mo+int(m2[i]),mi+int(m2[j])
                        if o-n_ not in Ib: continue
                        w=x[np.ix_(Ia[mo-mi],[i],[j],Ib[o-n_])][:,0,0,:]
                        if (o,n_) not in N: N[(o,n_)]=np.zeros((nd[o],nd[n_],len(Ib[o-n_])),dtype=dt)
                        if w.any(): p,q=off[(o,mo,i)],off[(n_,mi,j)]; N[(o,n_)][p:p+dim[mo],q:q+dim[mi]]=y@w.astype(dt)
            M=N; dim=nd; guard('half')
        s.sec={m:range(dim[m]) for m in sorted(dim)}; Ib={q:list(np.where(Q[-1]==q)[0]) for q in np.unique(Q[-1])}
        s.A=[{} for _ in range(s.nw)]
        N={m:sum(s.nu[k]*M[(m,m)][:,:,Ib[0].index(k)] for k in Ib[0] if s.nu[k]!=0) for m in s.sec}; I={}
        for m,x in N.items():
            e,v=np.linalg.eigh((x+x.T)/2); assert e[0]>0; I[m]=v/np.sqrt(e)@v.T
        s.I=I
        for (o,i) in list(M):
            y=M.pop((o,i))
            for c,k in enumerate(Ib[o-i]): s.A[k][i]=(I[o]@y[:,:,c]@I[i]).astype(s.dt)
            guard('half2')
        s.groups={q:np.where(s.qk==q)[0] for q in np.unique(s.qk)}; s.P=None
    def gamma(s,P):
        G=np.zeros((s.nw,s.nw)); L=[{m:P[m+int(s.qk[k])]@x@P[m] for m,x in s.A[k].items()} for k in range(s.nw)]
        for I in s.groups.values():
            for i in I:
                for j in I:
                    if j<=i: G[i,j]=G[j,i]=sum(float(np.vdot(L[i][m],s.A[j][m])) for m in L[i])
        return G
    def lowest(s,W,k=30,tol=1e-9):
        V=[]
        for q,I in s.groups.items():
            e,v=np.linalg.eigh((W[np.ix_(I,I)]+W[np.ix_(I,I)].T)/2)
            for a in range(len(I)):
                if abs(e[a])<1e-13*abs(W).max(): continue
                V.append((e[a],int(q),{m:sum(v[i,a]*s.A[I[i]][m] for i in range(len(I)) if abs(v[i,a])>1e-14) for m in s.sec if m+int(q) in s.sec}))
        def ap(P):
            o={m:np.zeros_like(x) for m,x in P.items()}
            for e,q,B in V:
                for m,x in B.items(): o[m+q]+=e*(x@P[m]@x.T)
            return {m:(x+x.T)/2 for m,x in o.items()}
        P=s.P or {m:np.eye(len(I),dtype=s.dt) for m,I in s.sec.items()}
        d=lambda a,b: sum(float(np.vdot(a[m],b[m])) for m in a)
        n0=math.sqrt(d(P,P)); P={m:x/n0 for m,x in P.items()}; Q=[P]; al=[];be=[]
        for it in range(k):             # Lanczos with full orthogonalisation
            guard('lanczos')
            w=ap(Q[-1]); al.append(d(w,Q[-1]))
            for _ in range(2):
                for q in Q: c=d(q,w); w={m:w[m]-c*q[m] for m in w}
            b=math.sqrt(d(w,w)); e,v=np.linalg.eigh(np.diag(al)+np.diag(be,1)+np.diag(be,-1)) if be else (np.array(al),np.ones((1,1)))
            if b*abs(v[-1,0])<tol or it==k-1: break
            be.append(b); Q.append({m:x/b for m,x in w.items()})
        P={m:sum(v[i,0]*Q[i][m] for i in range(len(Q))) for m in P}
        if sum(np.trace(x) for x in P.values())<0: P={m:-x for m,x in P.items()}
        s.P=P; return e[0],P
def FW(GU,GL,C,nu,reg=1e-9):
    mU,mL=GU@nu,GL@nu; cU,cL=GU-np.outer(mU,mU),GL-np.outer(mL,mL)
    def root(G):
        e,v=np.linalg.eigh((G+G.T)/2); e=np.maximum(e,0)+reg; return (v*np.sqrt(e))@v.T,(v/np.sqrt(e))@v.T
    a,ai=root(cU); b,bi=root(cL); u,sv,v=np.linalg.svd(a@C@b)
    MU=ai@(u*sv)@u.T@ai; ML=bi@(v.T*sv)@v@bi
    F=mU@C@mL-sv.sum()
    TU=np.eye(len(nu))-np.outer(nu,mU); TL=np.eye(len(nu))-np.outer(nu,mL); cc=mU@C@mL
    lU=C@mL-.5*cc*nu; lL=C.T@mU-.5*cc*nu
    WU=-.5*TU@MU@TU.T+.5*(np.outer(lU,nu)+np.outer(nu,lU)); WL=-.5*TL@ML@TL.T+.5*(np.outer(lL,nu)+np.outer(nu,lL))
    return F,WU,WL
def master(GUs,GLs,C,nu,x0):
    nU,nL=len(GUs),len(GLs); U_=np.array(GUs); L_=np.array(GLs)
    def f(x):
        F,WU,WL=FW(np.tensordot(x[:nU],U_,1),np.tensordot(x[nU:],L_,1),C,nu); g=np.concatenate([np.tensordot(U_,WU,2),np.tensordot(L_,WL,2)]); return F*1e3,g*1e3
    con=[{'type':'eq','fun':lambda x:x[:nU].sum()-1,'jac':lambda x:np.r_[np.ones(nU),np.zeros(nL)]},{'type':'eq','fun':lambda x:x[nU:].sum()-1,'jac':lambda x:np.r_[np.zeros(nU),np.ones(nL)]}]
    z=so.minimize(f,x0,jac=True,bounds=[(0,1)]*(nU+nL),constraints=con,method='SLSQP',options=dict(maxiter=60,ftol=1e-7)); x=np.maximum(z.x,0); x[:nU]/=x[:nU].sum(); x[nU:]/=x[nU:].sum(); return x
def solve(U,L,sgn,t,rounds=25,log=print,avg=None,gap=2e-5,ltol=1e-7):
    CT,CE=coeff(U.nl); nu=U.nu; one=lambda H:{m:np.eye(len(I),dtype=H.dt)/3**(H.n/2) for m,I in H.sec.items()}
    sg=mirror(U.nl) if L is None else None; ml=lambda g: g*np.outer(sg,sg)
    GU=[U.gamma(one(U))]; GL=[ml(GU[0]) if L is None else L.gamma(one(L))]; x=np.array([1.,1.]); best=9
    for rd in range(rounds):
        nU=len(GU)
        for _ in range(3):              # value of t with F = 0 on the present hull (inner value of the method)
            x=master(GU,GL,t*CT-sgn*CE,nu,x); a,b=np.tensordot(x[:nU],np.array(GU),1),np.tensordot(x[nU:],np.array(GL),1)
            g=lambda t_: FW(a,b,t_*CT-sgn*CE,nu)[0]
            t2=so.brentq(g,t-.2 if g(t-.2)<0 else t-1,t+1,xtol=1e-9) ; done=abs(t2-t)<1e-7; t=t2
            if done: break
        C=t*CT-sgn*CE; F,WU,WL=FW(a,b,C,nu)
        if avg: WU,WL=avg(WU),avg(WL)
        eU,PU=U.lowest(WU,tol=ltol)
        if L is None: eL=eU
        else: eL,PL=L.lowest(WL)
        ub=t-(eU+eL)/.5                 # heuristic size of the step still possible (T >= about .5 on the relevant states)
        log('   round %2d  inner t %.6f  lowest sum %.2e  atoms %d'%(rd,t,eU+eL,len(GU)),flush=True)
        if eU+eL>-gap: break
        gu=U.gamma(PU); gl=ml(gu) if L is None else L.gamma(PL)
        if avg: gu,gl=avg(gu),avg(gl)
        GU.append(gu); GL.append(gl); x=np.r_[x[:nU]*.9,.1,x[nU:]*.9,.1]
        # drop atoms without weight
        if len(GU)>30:
            pass
    return t,eU+eL,(WU,WL,C)
if __name__=='__main__':
    for a in sys.argv[1:]:
        k,rw=a.split(':')[:2]; hx=None if rw=='3' else rows_patch(int(rw)); sy=a.endswith(':m'); dt=np.float32 if a.endswith('m') else np.float64; U=Half(k,'U',hx,dt=dt); L=None if sy else Half(k,'L',hx,dt=dt); avg=su2_avg(U.nl); res={}
        for sgn,t0 in ((1,.05),(-1,0.)):
            t,e,_=solve(U,L,sgn,t0,avg=avg,log=lambda *x,**y: print(*x,**y) if '-v' in os.environ.get('V','') else None); res[sgn]=t; print('%s sign %+d: t = %.6f, rest %.1e'%(a,sgn,t,e),flush=True)
        hi,lo=res[1],-res[-1]; print('L1VALUE %s E/T [%.5f, %.5f] f = %.5f  RSS %.0f'%(a,lo,hi,1-(1+lo)/(1+hi),rss()),flush=True)
