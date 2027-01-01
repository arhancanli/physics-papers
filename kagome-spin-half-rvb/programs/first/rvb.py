"""Program A, self-contained. Nearest-neighbour RVB, spin 1/2, plain kagome. Half patches, reduced by SU(2); certificate t T +- E >= 0 from one positive matrix on a half.
Coordinates: honeycomb vertices (X,Y), X in units sqrt3/2, Y in 1/2. Y mod 3 = 1: neighbours (0,-2),(1,1),(-1,1); Y mod 3 = 2: (0,2),(1,-1),(-1,-1). Face (i,J), i+J odd: centre (i,3J). Edge e_k: (2k,-1)-(2k,1).
Labels of an outer leg: 0 = arrow in, 1,2 = arrow out with spin. Labels at the inner end of a bond: 0 = arrow away, 1,2 = arrow here with spin. Bond form sum_s |g_s><g_s|, g_s = (0,s)+(s,0) = (N*N - Z*Z)/(2r) + spin terms, N = p + r q, Z = p - r q."""
import numpy as np, sys, os, time, resource, threading, itertools
from math import factorial as fa, sqrt
F4=np.float32; MB=float(os.environ.get('MB','600'))
def rs(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
def _dog():
    while True:
        if rs()>MB: print('WATCHDOG memory',int(rs()),flush=True); os._exit(3)
        time.sleep(.1)
threading.Thread(target=_dog,daemon=True).start()
# ---------------------------------------------------------------- geometry
def nbs(v):
    x,y=v; r=y%3; assert r in (1,2)
    return [(x,y-2),(x+1,y+1),(x-1,y+1)] if r==1 else [(x,y+2),(x-1,y-1),(x+1,y-1)]     # both anticlockwise: down, right up, left up / up, left down, right down
def face(f): i,J=f; assert (i+J)%2; return [(i,3*J+2),(i-1,3*J+1),(i-1,3*J-1),(i,3*J-2),(i+1,3*J-1),(i+1,3*J+1)]
def edge(a,b): return (min(a,b),max(a,b))
def ek(k): return edge((2*k,-1),(2*k,1))
# ---------------------------------------------------------------- tensors
_s=1/sqrt(2); _e=np.zeros((3,3)); _e[1,2]=_s; _e[2,1]=-_s
TV=np.zeros((3,3,3)); TV[0,0,0]=1; TV[:,:,0]+=_e; TV[0,:,:]+=_e; TV[:,0,:]+=_e.T      # singlets anticlockwise: (0,1),(1,2),(2,0)
U3=np.eye(3)
def op1(c,r=1.):
    return {'p':np.diag([1.,0,0]),'q':np.diag([0.,1,1]),'N':np.diag([1.,r,r]),'Z':np.diag([1.,-r,-r]),'u':np.outer(U3[0],U3[1]),'v':np.outer(U3[0],U3[2]),'U':np.outer(U3[1],U3[0]),'V':np.outer(U3[2],U3[0])}[c]
# reduced double index of an inner edge: 0: (0,0), 1: sum(s,s), 2,3: (s,0), 4,5: (0,s); of an outer leg (label): 0 (0,0), 1 (s,s) both, 2,3: (0,s) , 4,5: (s,0) in the label basis
RI=np.zeros((6,3,3)); RI[0,0,0]=1; RI[1,1,1]=RI[1,2,2]=1; RI[2,1,0]=RI[3,2,0]=1; RI[4,0,1]=RI[5,0,2]=1
BF=np.zeros((6,6)); BF[0,1]=BF[1,0]=1; BF[2,4]=BF[4,2]=BF[3,5]=BF[5,3]=1        # bond form between the inner ends (reduced)
RO=np.stack([RI[1],RI[0],RI[2],RI[3],RI[4],RI[5]])     # outer: label (0,0) <- sum(s,s); (s,s) <- (0,0); (0,s) <- ket s, bra 0; (s,0) <- ket 0, bra s
# INNER(v,u): the leg from v (in the window) to u carries the label of the window itself (its spin belongs to the neighbour). Label a = 0, 1, 2; for a spin the label is turned by epsilon, so that it transforms like the spin of an outer label: 1 -> |2>, 2 -> -|1>.
INNER=[lambda v,u:False]
RINN=np.zeros((9,3,3)); _pi=[0,2,1]; _sg=[1.,1.,-1.]
for _a in range(3):
    for _b in range(3): RINN[3*_a+_b,_pi[_a],_pi[_b]]=_sg[_a]*_sg[_b]
CODE9=np.arange(9).reshape(3,3)
CODE=np.array([[0,2,3],[4,1,-1],[5,-1,1]])               # (label row, label column) -> reduced outer index
def best_order(S,cut,bonds):
    """contraction order with the smallest peak number of open indices (greedy from every start)"""
    out=None; inner={v:[u for u in nbs(v) if u in S and edge(u,v) not in cut] for v in S}; free={v:sum(1 for u in nbs(v) if u not in S and edge(u,v) not in cut and edge(u,v) not in bonds) for v in S}
    for v0 in sorted(S):
        done=[v0]; D={v0}; w=free[v0]+len(inner[v0]); pk=w; tot=6**w
        while len(done)<len(S):
            c=[(w+free[v]+sum(-1 if u in D else 1 for u in inner[v]),v) for v in S if v not in D and any(u in D for u in inner[v])]
            if not c: c=[(w+free[v]+len(inner[v]),v) for v in S if v not in D]
            w,v=min(c); D.add(v); done.append(v); pk=max(pk,w); tot+=6**w
        if out is None or (pk,tot)<out[0]: out=((pk,tot),done)
    return out[1],out[0][0]
class Half:
    """V: vertices; cut: edges closed by N (r = rc) at every end in V; bonds: open edges with one end in V (ordered)"""
    def __init__(s,V,cut,bonds,rc,order=None):
        S=set(V); cut=set(cut); bonds=list(bonds); s.V,s.peak=best_order(S,cut,bonds); s.rc=rc; s.outer=[]; s.net=[]; s.g=len(bonds)
        for v in s.V:
            for u in nbs(v):
                e=edge(u,v)
                if u not in S and e not in cut and e not in bonds: s.outer.append((v,u))
        c=(sum(v[0] for v in s.V)/len(s.V)*sqrt(3)/2,sum(v[1] for v in s.V)/len(s.V)/2); ang=lambda l:np.arctan2((l[0][1]+l[1][1])/4-c[1],((l[0][0]+l[1][0])/2)*sqrt(3)/2-c[0])
        s.outer.sort(key=ang); s.n=len(s.outer); s.shp=[9 if INNER[0](*l) else 6 for l in s.outer]; oi={l:q for q,l in enumerate(s.outer)}
        for v in s.V:
            T=np.einsum('abc,def->adbecf',TV,TV); ax=[]
            for k,u in enumerate(nbs(v)):
                e=edge(u,v)
                if e in cut: M=op1('N',rc)[None]; ax.append(('c',v,u))
                elif e in bonds: M=np.eye(9).reshape(9,3,3); ax.append(('b',bonds.index(e)))
                elif u in S: M=RI if v<u else np.tensordot(BF,RI,1); ax.append(('e',e))
                else: M=RINN if INNER[0](v,u) else RO; ax.append(('o',oi[(v,u)]))
                T=np.moveaxis(np.tensordot(M,T,([1,2],[2*k,2*k+1])),0,2*k)[(slice(None),)*(2*k+1)+(None,)]
            T=T.reshape([T.shape[0],T.shape[2],T.shape[4]]); a2=[a for a in ax if a[0]!='c']; T=T.reshape([T.shape[i] for i,a in enumerate(ax) if a[0]!='c']); s.net.append((T.astype(F4),a2))
    def tensor(s,word):
        """word: list of 3x3 matrices, one per bond. The first outer legs are done value by value (memory)"""
        ns=max(0,min(s.n-1,int(os.environ.get('SLICE','1')))); sz_=lambda L:int(np.prod(L,dtype=np.int64)); out=np.zeros((sz_(s.shp[:ns]),sz_(s.shp[ns:])),F4)
        for c,val in enumerate(itertools.product(*[range(x) for x in s.shp[:ns]])):
            cur=None
            for T,ax in s.net:
                a2=list(ax)
                for t in ax:
                    if t[0]=='b': j=a2.index(t); T=np.tensordot(T,np.asarray(word[t[1]]).reshape(9).astype(F4),(j,0)); a2.pop(j)
                    elif t[0]=='o' and t[1]<ns: j=a2.index(t); T=np.take(T,val[t[1]],axis=j); a2.pop(j)
                if cur is None: cur,ca=T,a2
                else:
                    con=[a for a in a2 if a in ca]; cur=np.tensordot(cur,T,([ca.index(a) for a in con],[a2.index(a) for a in con])); ca=[a for a in ca if a not in con]+[a for a in a2 if a not in con]
            out[c]=np.transpose(cur,[ca.index(('o',q)) for q in range(ns,s.n)]).reshape(-1)
        return np.append(out.reshape(-1),F4(0))
# ---------------------------------------------------------------- SU(2); j = 2J, m = 2M
def cg(j1,m1,j2,m2,j,m):
    if m1+m2!=m or abs(m1)>j1 or abs(m2)>j2 or abs(m)>j or j<abs(j1-j2) or j>j1+j2 or (j1+j2+j)%2: return 0.
    f=lambda x: fa(x//2); p=(j+1)*f(j+j1-j2)*f(j-j1+j2)*f(j1+j2-j)/f(j1+j2+j+2)*f(j+m)*f(j-m)*f(j1-m1)*f(j1+m1)*f(j2-m2)*f(j2+m2); z=0.
    for k in range(0,(j1+j2-j)//2+1):
        a=[2*k,j1+j2-j-2*k,j1-m1-2*k,j2+m2-2*k,j-j2+m1+2*k,j-j1-m2+2*k]
        if min(a)<0: continue
        q=1
        for x in a: q*=f(x)
        z+=(-1)**k/q
    return sqrt(p)*z
def hwbasis(n):
    import scipy.sparse as sp
    H={0:sp.csc_matrix(np.ones((1,1)))}; e=[sp.csc_matrix(U3[:,[l]]) for l in range(3)]; JM=sp.csr_matrix((1,1)); dn=sp.csr_matrix(([1.],([2],[1])),shape=(3,3))
    for q in range(n):
        N={}
        for j,X in H.items():
            N.setdefault(j,[]).append(sp.kron(X,e[0],'csc')); N.setdefault(j+1,[]).append(sp.kron(X,e[1],'csc'))
            if j>0: N.setdefault(j-1,[]).append((sqrt(j)*sp.kron(X,e[2],'csc')-sp.kron(JM@X,e[1],'csc')/sqrt(j))/sqrt(j+1))
        H={j:sp.hstack(L,'csc') for j,L in N.items()}; JM=sp.kron(JM,sp.identity(3),'csr')+sp.kron(sp.identity(3**q),dn,'csr')
    return H
# spherical components of the bond operators, spin on the outer legs
TP={'m':{1:(1.,'v'),-1:(-1.,'u')},'t':{1:(1.,'U'),-1:(1.,'V')}}
def irreps(typ):
    cur=[(0,{0:[(1.,())]})]
    for c in typ:
        if c in 'NZpq': cur=[(k,{q:[(a,w+(c,)) for a,w in L] for q,L in d.items()}) for k,d in cur]; continue
        nx=[]
        for k,d in cur:
            for K in ((k+1,k-1) if k else (1,)):
                D={Q:[(a*a2*cg(k,Q-q2,1,q2,K,Q),w+(o,)) for q2,(a2,o) in TP[c].items() if abs(cg(k,Q-q2,1,q2,K,Q))>1e-14 for a,w in d[Q-q2]] for Q in range(-K,K+1,2)}; nx.append((K,D))
        cur=nx
    return cur
class Red:
    _hw={}
    def __init__(s,H):
        s.H=H; n=s.n=H.n
        if n not in Red._hw:
            cache=os.environ.get('HW','')+'/hw%d.npz'%n; B=None if os.path.exists(cache) else hwbasis(n); idx=np.arange(3**n); sz=np.zeros(3**n,int)
            for q in range(n): d=(idx//3**q)%3; sz+=(d==1).astype(int)-(d==2)
            sec={M:np.nonzero(sz==M)[0] for M in range(n+1)}; C={j:B[j].tocsr()[sec[j]] for j in B} if B else {int(k[1:]):a for k,a in np.load(cache).items()}
            if B and os.environ.get('HW') and n<9: np.savez(cache,**{'j%d'%j:x.toarray().astype(F4) for j,x in C.items()})
            Red._hw[n]=(sec,C)
        s.sec,s.C=Red._hw[n]; s.mul={j:X.shape[1] for j,X in s.C.items()}; nh=n//2; nl=n-nh; BAD=2**29; s.lo=3**nl
        w_=np.cumprod([1]+s.H.shp[::-1])[::-1]       # w_[q+1] = weight of the code of leg q
        def table(k,w0,q0=0):
            if k==0: return np.zeros((1,1),np.int32)
            lab=np.array(np.unravel_index(np.arange(3**k),(3,)*k)).T; T=np.zeros((3**k,3**k),np.int64)
            for q in range(k): c=(CODE9 if s.H.shp[q0+q]==9 else CODE)[lab[:,q]][:,lab[:,q]]; T+=np.where(c<0,BAD,c*int(w_[q0+q+1]))
            return np.minimum(T,BAD).astype(np.int32)
        s.TA,s.TB=table(nh,1),table(nl,1,nh)
    def block(s,t,j,jp,chunk=int(os.environ.get('CHUNK','1200'))):
        r,c=s.sec[j],s.sec[jp]; Bj,Bp=s.C[j],(s.C[jp].T if isinstance(s.C[jp],np.ndarray) else s.C[jp].T.tocsr()); out=np.zeros((Bj.shape[1],Bp.shape[0]),F4); top=len(t)-1; ch,cl=c//s.lo,c%s.lo
        for i in range(0,len(r),chunk):
            q=r[i:i+chunk]; ix=s.TA[q//s.lo][:,ch]; ix+=s.TB[q%s.lo][:,cl]; np.minimum(ix,top,out=ix); out+=(Bj[i:i+chunk].T@(Bp@t[ix].T).T).astype(F4)
        return out
    def reduced(s,typ,rcs):
        res=[]
        for k,d in irreps(typ):
            R={}
            for q,L in d.items():
                t=0
                for a,w in L: t=t+F4(a)*s.H.tensor([op1(o,r) for o,r in zip(w,rcs)])
                for jp in s.C:
                    j=jp+q
                    if j in s.C and abs(cg(jp,jp,k,q,j,j))>1e-12: R[j,jp]=s.block(t,j,jp)/F4(cg(jp,jp,k,q,j,j))
            res.append((k,R))
        return res
# ---------------------------------------------------------------- operators of one half, divided by N = all bonds cut
def tr(typ): return typ.translate(str.maketrans('mt','tm'))
class Ops:
    def __init__(s,H,rcs,log=print):
        t0=time.time(); s.g=H.g; s.rcs=rcs; R=Red(H); s.mul=R.mul; s.W={}; ev=[]
        for (j,_),b in R.reduced('N'*s.g,rcs)[0][1].items():
            b=b.astype(float); e,U=np.linalg.eigh((b+b.T)/2); assert e[0]>0,('N is not positive',j,e[0]); s.W[j]=U/np.sqrt(e); ev+=[e[0],e[-1]]
        s.eig=(min(ev),max(ev)); s.ops={}
        for typ in itertools.product('NZmt',repeat=s.g):
            typ=''.join(typ); cnt={}
            for k,B in R.reduced(typ,rcs):
                al=cnt.get(k,0); cnt[k]=al+1; s.ops.setdefault(k,[]).append(((typ,al),{(j,jp):(s.W[j].T@b@s.W[jp]).astype(F4) for (j,jp),b in B.items()}))
        s.idx={k:{o[0]:i for i,o in enumerate(L)} for k,L in s.ops.items()}
        log('  half: outer legs',H.n,'bonds',s.g,'operators',{k:len(L) for k,L in s.ops.items()},'eig N %.3g %.3g'%s.eig,'t %.0f rss %d'%(time.time()-t0,rs()))
    def transposed(s):
        """the operators as they act on the other side: index w <-> transpose of T[w]"""
        o=object.__new__(Ops); o.g,o.rcs,o.mul,o.idx=s.g,s.rcs,s.mul,s.idx; o.ops={k:[(y,{(jp,j):F4(sqrt((j+1)/(jp+1)))*a.T for (j,jp),a in A.items()}) for y,A in L] for k,L in s.ops.items()}; return o
    def combine(s,M):
        """M psd per rank -> list of operators with sum a . a^T = the map"""
        F=[]
        for k,m in M.items():
            e,U=np.linalg.eigh((m+m.T)/2)
            for r in range(len(e)):
                if e[r]>1e-7:
                    v=U[:,r]*sqrt(e[r]); keys=s.ops[k][0][1].keys(); F.append({x:sum(F4(v[i])*s.ops[k][i][1][x] for i in range(len(v)) if abs(v[i])>1e-8) for x in keys})
        return F
    def linear(s,l): L={j:sum(F4(l[i])*A[j,j] for i,(_,A) in enumerate(s.ops[0])) for j in s.mul}; return {j:(x+x.T)/2 for j,x in L.items()}
    def top(s,F,L,Y=None,it=80,tol=2e-6):
        """largest eigenvalue of P -> sum a P a^T - L P - P L"""
        J=s.mul; Y=Y or {j:np.eye(n,dtype=F4) for j,n in J.items()}; al=F4(1.); old=9.
        for q in range(it):
            Z={}
            for j in J: x=L[j]@Y[j]; Z[j]=al*Y[j]-x-x.T
            for A in F:
                for (j,jp),a in A.items(): Z[j]+=(a@Y[jp])@a.T
            nY=sum((j+1)*float((y**2).sum()) for j,y in Y.items()); lam=sum((j+1)*float((Z[j]*Y[j]).sum()) for j in J)/nY-1; nr=sqrt(sum((j+1)*float((z**2).sum()) for z,j in zip(Z.values(),Z))); Y={j:(z+z.T)/F4(2*nr) for j,z in Z.items()}
            if q%5==4:
                if abs(lam-old)<tol: break
                old=lam
        return lam,Y
    def gram(s,Y):
        G={}; J=s.mul; nn=sum((j+1)*float((y**2).sum()) for j,y in Y.items())
        for k,L in s.ops.items():
            n=len(L); g=np.zeros((n,n))
            for i in range(n):
                T={(j,jp):Y[j]@a@Y[jp] for (j,jp),a in L[i][1].items()}
                for q in range(i,n): g[i,q]=g[q,i]=sum((j+1)*float((T[j,jp]*L[q][1][j,jp]).sum()) for (j,jp) in T)/nn
            G[k]=g
        return G
BLOCK=int(os.environ.get('BLOCK','1'))       # number of consecutive steps that are cut together (from w on)
def forms(o,new=0):
    """coefficients of T (the BLOCK steps cut) and E = (2 r)^BLOCK x (all open) - T in the bond words; new = 0 only"""
    assert new==0; CT,CE={}, {}
    for k,L in o.ops.items():
        a,b=[],[]
        for (typ,al),_ in L:
            c=1.
            for i,x in enumerate(typ): c*={'N':1.,'Z':-1.}.get(x,2*o.rcs[i])
            t=typ[:BLOCK]=='N'*BLOCK; a.append(c if t else 0.); b.append(0. if t else c)
        CT[k],CE[k]=np.array(a),np.array(b)
    return CT,CE
def psd_pow(G,p,eps=1e-7):
    e,U=np.linalg.eigh((G+G.T)/2); e=np.maximum(e,eps*max(e[-1],1e-9)); return (U*e**p)@U.T
def best(GU,GL,C,i0):
    """optimal majorants and linear parts for given Gram matrices; value = needed top - 0"""
    MU,ML={}, {}; val=0.; lU=lL=None
    for k in GU:
        a,b=psd_pow(GU[k],.5),psd_pow(GL[k],.5); K=a@np.diag(C[k])@b
        if k==0:
            f,h=a[:,i0]/np.linalg.norm(a[:,i0]),b[:,i0]/np.linalg.norm(b[:,i0]); c0=f@K@h; x,y=K@h-.5*c0*f,K.T@f-.5*c0*h; K=K-np.outer(x,h)-np.outer(f,y); ai,bi=psd_pow(GU[k],-.5),psd_pow(GL[k],-.5); lU,lL=ai@x,bi@y; val-=c0
        U,sv,Vt=np.linalg.svd(K); val+=sv.sum(); ai,bi=psd_pow(GU[k],-.5),psd_pow(GL[k],-.5); MU[k]=ai@(U*sv)@U.T@ai; ML[k]=bi@(Vt.T*sv)@Vt@bi
    return val,MU,ML,lU,lL
def edge_t(ou,ol,sign,new=0,rounds=30,tol=.01,verbose=False,mirror=False):
    """smallest t (found) with t T + sign E >= 0 by the map. ou: operators of U, ol: transposed operators of L"""
    CT,CE=forms(ou,new); i0=ou.idx[0][('N'*ou.g,0)]; Y0={j:np.eye(n,dtype=F4) for j,n in ou.mul.items()}; GU=ou.gram(Y0); GL=ol.gram({j:np.eye(n,dtype=F4) for j,n in ol.mul.items()}); up=9.; YU=YL=None
    def troot(GU,GL):
        a,b=-.5,3.               # t < 0 is allowed: windows whose E/T lies on one side of 0
        for _ in range(40):
            t=(a+b)/2; v=best(GU,GL,{k:t*CT[k]+sign*CE[k] for k in CT},i0)[0]
            if v<=0: b=t
            else: a=t
        return b
    for r in range(rounds):
        t=troot(GU,GL); C={k:t*CT[k]+sign*CE[k] for k in CT}; v,MU,ML,lU,lL=best(GU,GL,C,i0); a,YU=ou.top(ou.combine(MU),ou.linear(lU),YU); b,YL=ol.top(ol.combine(ML),ol.linear(lL),YL) if not mirror else (a,YU); lam=max(a,b); slope=.7; u=t+max(lam,0)/slope
        if u<up: up=u; keep=(t,lam,MU,ML,lU,lL,YU,YL)
        if verbose: print('      round',r,'t(lower for this method) %.5f'%t,'top %.6f %.6f'%(a,b),'upper about %.5f'%u,flush=True)
        if lam<tol*max(abs(t),1e-3): break
        w=max(.12,1./(r+2)); gu,gl=ou.gram(YU),ol.gram(YL); GU={k:(1-w)*GU[k]+w*gu[k] for k in GU}; GL={k:(1-w)*GL[k]+w*gl[k] for k in GL}
    return t,up,keep
def exact(ou,olraw,sign,new=0,it=60,tol=1e-5,seed=0):
    """largest theta with sign*E x = theta T x in the sector of total spin 0 (locally optimal conjugate gradients): the true edge, no certificate. olraw: operators of L (not transposed)"""
    CT,CE=forms(ou,new); J=ou.mul; rnd=np.random.default_rng(seed)
    def app(X):
        A={j:np.zeros_like(x) for j,x in X.items()}; B={j:np.zeros_like(x) for j,x in X.items()}
        for k,L in ou.ops.items():
            for i,(_,a) in enumerate(L):
                b=olraw.ops[k][i][1]; ct,ce=CT[k][i],sign*CE[k][i]
                for (j,jp),m in a.items():
                    y=(m@X[jp])@b[jp,j]; g=-1. if ((j-jp+k)//2)%2 else 1.
                    if ct: B[j]+=F4(g*ct)*y
                    if ce: A[j]+=F4(g*ce)*y
        return A,B
    dot=lambda x,y:sum(float((x[j]*y[j]).sum(dtype=float)) for j in x); lin=lambda c,V:{j:sum(F4(a)*v[j] for a,v in zip(c,V)) for j in V[0]}
    x={j:rnd.normal(size=(n,n)).astype(F4) for j,n in J.items()}; Ax,Bx=app(x); P=None; old=9.
    for q in range(it):
        th=dot(x,Ax)/dot(x,Bx); r={j:Ax[j]-F4(th)*Bx[j] for j in x}; Ar,Br=app(r); V,AV,BV=[x,r],[Ax,Ar],[Bx,Br]
        if P is not None: V.append(P[0]); AV.append(P[1]); BV.append(P[2])
        nr=[1/sqrt(dot(v,v)) for v in V]; Ga=np.array([[dot(v,w) for w in AV] for v in V]); Gb=np.array([[dot(v,w) for w in BV] for v in V]); d=np.diag(nr); Ga=d@(Ga+Ga.T)@d/2; Gb=d@(Gb+Gb.T)@d/2
        e,U=np.linalg.eigh(Gb); ke=e>1e-6*e[-1]; W=U[:,ke]/np.sqrt(e[ke]); la,Y=np.linalg.eigh(W.T@Ga@W); c=d@(W@Y[:,-1]); c0=c.copy(); c0[0]=0
        P=(lin(c0,V),lin(c0,AV),lin(c0,BV)); x,Ax,Bx=lin(c,V),lin(c,AV),lin(c,BV)
        if abs(la[-1]-old)<tol*abs(la[-1]): break
        old=la[-1]
    return float(la[-1])
def balance(H1):
    """weight r of the cut such that Z has a symmetric range on the (single) open bond; H1 has the cut weight 1 on the other edges"""
    R=Red(H1); tp,tq=H1.tensor([op1('p')]),H1.tensor([op1('q')]); r=1.; pj={j:R.block(tp,j,j).astype(float) for j in R.C}; qj={j:R.block(tq,j,j).astype(float) for j in R.C}
    for it in range(30):
        lo,hi=9,-9
        for j in pj:
            n=pj[j]+r*qj[j]; e,U=np.linalg.eigh((n+n.T)/2); W=U/np.sqrt(e); x=np.linalg.eigvalsh(W.T@((pj[j]+pj[j].T)/2)@W); lo,hi=min(lo,x[0]),max(hi,x[-1])
        mid=(lo+hi)/2; rn=r*mid/(1-mid)
        if abs(rn/r-1)<1e-5: break
        r=rn
    return r
def rows_up(ns): c=0 if ns[0]%2 else -1; return [(c-(n-1)+2*q,j) for j,n in enumerate(ns,1) for q in range(n)]     # row 1 sits on the line edges e_k, k = -(m//2) .. m-m//2-1
def patch_rows(ns,word):
    """upper half of the mirror patch: rows ns of faces above the line; vertices of these faces with Y > 0; word over the line edges e_k"""
    m=ns[0]; ks=list(range(-(m//2),m-m//2)); V={v for f in rows_up(ns) for v in face(f)}; assert min(v[1] for v in V)==1
    return V,{ek(k) for k,c in zip(ks,word) if c=='C'},[ek(k) for k,c in zip(ks,word) if c=='o']
if __name__=='__main__':
    t0=time.time(); ns=[int(c) for c in sys.argv[1]]; vb=os.environ.get('V')=='1'
    for wd in sys.argv[2:]:
        i=wd.index('o'); V,cut,bonds=patch_rows(ns,wd[:i]+'o'+'C'*(len(wd)-i-1)); rc=balance(Half(V,cut,bonds,1.)); V,cut,bonds=patch_rows(ns,wd); H=Half(V,cut,bonds,rc); ou=Ops(H,[rc]*len(bonds),log=lambda *a:print(*a,flush=True)); ol=ou.transposed()
        f=lambda a,b:1-(1-a)/(1+b)
        if os.environ.get('EXACT','1')=='1': ex=[exact(ou,ou,sg) for sg in (-1,1)]; print('   true edges, total spin 0: E in [-%.5f, %.5f] T'%tuple(ex),'f = %.4f'%f(*ex),'t %.0f rss %d'%(time.time()-t0,rs()),flush=True)
        r=[edge_t(ou,ol,sg,verbose=vb) for sg in (1,-1)]
        print('RESULT A rows',sys.argv[1],wd,'rc %.4f'%rc,'E in [-%.5f, %.5f] T (limit of the method %.5f %.5f)'%(r[0][1],r[1][1],r[0][0],r[1][0]),'f <= %.4f (%.4f)'%(f(r[0][1],r[1][1]),f(r[0][0],r[1][0])),'t %.0f rss %d'%(time.time()-t0,rs()),flush=True)
