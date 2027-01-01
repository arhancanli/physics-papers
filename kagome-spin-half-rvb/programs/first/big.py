"""Memory-lean version of sym.py for halves with 10 legs and three open bonds: blocks (j,j') only for j <= j', the others by transposition. usage: big.py ROWS WORD ; env TH (parallel tasks), ROUNDS, ITS, KTOL, SIGNS, R (weight rc), OUT, G0 (start file)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from sym import *
from concurrent.futures import ThreadPoolExecutor
TH=int(os.environ.get('TH','1')); lg=lambda *a:print(*a,'t %.0f rss %d'%(time.time()-T0,rs()),flush=True)
def sign_table(g):
    """exact, from the letters: T_q^T = G_q T_-q ; c = G_k^T (a_w'[jp,j] = sum_w c[w,w'] sqrt a_w[j,jp]^T up to a sign of (k,j,jp)), Pi = ph * c. (The old numerical table stops with IndexError for three open bonds.)"""
    N={}; T1={'N':'N','Z':'Z','u':'U','U':'u','v':'V','V':'v'}; W=[''.join(w) for w in itertools.product('NZuvUV',repeat=g)]; wi={w:i for i,w in enumerate(W)}; vec={}
    for typ in itertools.product('NZmt',repeat=g):
        typ=''.join(typ); cnt={}
        for k,d in irreps(typ):
            al=cnt.get(k,0); cnt[k]=al+1; N.setdefault(k,[]).append((typ,al)); i=len(N[k])-1
            for q,x in d.items():
                v=np.zeros(len(W))
                for a,w in x: v[wi[''.join(w)]]+=a
                vec[k,i,q]=v
    P=np.array([wi[''.join(T1[c] for c in w)] for w in W]); c={}; Pi={}
    for k,L in N.items():
        A=np.array([vec[k,i,k][P] for i in range(len(L))]); B=np.array([vec[k,i,-k] for i in range(len(L))]); G=np.linalg.lstsq(B.T,A.T,rcond=None)[0].T; assert np.allclose(G@B,A,atol=1e-9); G=np.round(G,12); d=np.array([t.count('m')-t.count('t') for t,_ in L]); ph=np.array([1. if x in (0,1,-3,4,-4) else -1. for x in d]); c[k]=G.T; Pi[k]=c[k]*ph[:,None]
    return Pi,c,N
def sign_table_old(g):
    U,L,cut,bonds=halves([3],'C'*(3-g)+'o'*g); o=Ops(Half(U,cut,bonds,1.),[1.]*g,log=lambda *a:None); Pi=signs(o); c={}
    for k,L_ in o.ops.items():        # c_w without the phase: a_w'[jp,j] = c_w sqrt a_w[j,jp]^T (up to a sign that depends on k,j,jp only)
        n=len(L_); S=np.zeros((n,n))
        for i,((typ,al),_) in enumerate(L_):
            d=typ.count('m')-typ.count('t'); ph=1 if d in (0,1,-3,4,-4) else -1; q=o.idx[k][(tr(typ),al)]; S[i,q]=Pi[k][i,q]*ph
        c[k]=S
    return Pi,c,{k:[y for y,_ in L_] for k,L_ in o.ops.items()}
NSL=int(os.environ.get("NSL","8"))
def mix(f,A):
    if A.dtype==F4: return np.tensordot(f,A,1)
    B=0
    for i in range(0,len(A),NSL): B=B+np.tensordot(f[:,i:i+NSL],A[i:i+NSL].astype(F4),1)
    return B
class Lean:
    def __init__(s,H,rcs,g):
        s.g,s.rcs=g,rcs; s.Pi,s.c,s.names=sign_table(g); s.idx={k:{y:i for i,y in enumerate(L)} for k,L in s.names.items()}; s.ops={k:[(y,None) for y in L] for k,L in s.names.items()}
        R=s.R=Red(H); J=s.mul=R.mul; pool=ThreadPoolExecutor(TH); t=H.tensor([op1('N',r) for r in rcs]); s.W={}; ev=[]
        for j,b in zip(J,pool.map(lambda j:R.block(t,j,j),J)):
            b=b.astype(float); e,U=np.linalg.eigh((b+b.T)/2); assert e[0]>0; s.W[j]=(U/np.sqrt(e)).astype(F4); ev+=[e[0],e[-1]]
        lg('N done, eig %.4g %.4g'%(min(ev),max(ev))); s.st={}
        for k,L in s.names.items(): s.st[k]={(j,j-q):np.zeros((len(L),J[j],J[j-q]),np.float16 if os.environ.get('HALFP')=='1' else F4) for q in range(-k,k+1,2) if q<=0 for j in J if j-q in J and abs(cg(j-q,j-q,k,q,j,j))>1e-12}
        types=sorted({y[0] for L in s.names.values() for y in L})
        def one(typ):
            cnt={}
            for k,d in irreps(typ):
                al=cnt.get(k,0); cnt[k]=al+1; i=s.idx[k][(typ,al)]
                for q,L in d.items():
                    if q>0: continue
                    t=0
                    for a,w in L: t=t+F4(a)*H.tensor([op1(o,r) for o,r in zip(w,rcs)])
                    for (j,jp),S in s.st[k].items():
                        if j-jp==q: S[i]=s.W[j].T@(R.block(t,j,jp)/F4(cg(jp,jp,k,q,j,j)))@s.W[jp]
            return typ
        for n,typ in enumerate(pool.map(one,types)):
            if n%8==0: lg('built',n+1,'of',len(types))
        s.pool=pool; lg('operators',{k:len(L) for k,L in s.names.items()},'bytes %.2g'%sum(a.nbytes for S in s.st.values() for a in S.values()))
    def app(s,V,Lj,Y):
        """sum over Kraus rows of V, minus L Y - Y L"""
        CH=int(os.environ.get('OPCH','4')); Z={j:-(Lj[j]@Y[j]) for j in s.mul}; Z={j:z+z.T for j,z in Z.items()}
        def job(a):
            k,j,jp,c=a; A=s.st[k][j,jp]; n,p,q=A.shape; f=V[k][c:c+CH]; out=[]
            B=mix(f,A); z=np.zeros((p,p),F4)
            for b in B: z+=(b@Y[jp])@b.T
            out.append((j,z))
            if j!=jp:
                B=mix((f@s.c[k].T).astype(F4),A); z=np.zeros((q,q),F4)      # row index w' -> w
                for b in B: z+=(b.T@Y[j])@b
                out.append((jp,F4((j+1)/(jp+1))*z))
            return out
        for r in s.pool.map(job,[(k,j,jp,c) for k in V for (j,jp) in s.st[k] for c in range(0,len(V[k]),CH)]):
            for j,z in r: Z[j]+=z
        return {j:(z+z.T)/2 for j,z in Z.items()}
    def gram(s,Y):
        nn=sum((j+1)*float((y**2).sum()) for j,y in Y.items()); G={k:np.zeros((len(L),)*2) for k,L in s.names.items()}
        def job(a):
            k,j,jp=a; A=s.st[k][j,jp]; n=len(A); g=np.empty((n,n))
            for i in range(n):
                y=((Y[j]@A[i].astype(F4,copy=False))@Y[jp]).ravel()
                for i0 in range(0,n,4): x=A[i0:i0+4].astype(F4,copy=False); g[i,i0:i0+4]=x.reshape(len(x),-1)@y
            return a,(j+1)*g.astype(float)
        for (k,j,jp),g in s.pool.map(job,[(k,j,jp) for k in s.st for (j,jp) in s.st[k]]):
            G[k]+=g
            if j!=jp: G[k]+=s.c[k].T@g@s.c[k]
        return {k:(g+g.T)/2/nn for k,g in G.items()}
def top(o,M,l,Y,its,tol):
    V={}
    for k,m in M.items(): e,U=np.linalg.eigh((m+m.T)/2); ke=e>max(1e-7,KT*e[-1]); V[k]=(U[:,ke]*np.sqrt(e[ke])).T.astype(F4)
    Lj={j:np.tensordot(l.astype(F4),o.st[0][j,j].astype(F4),1) for j in o.mul}; Lj={j:(x+x.T)/2 for j,x in Lj.items()}; app=lambda Y:o.app(V,Lj,Y)
    dot=lambda x,y:sum((j+1)*float((x[j]*y[j]).sum(dtype=float)) for j in x); lin=lambda c,W:{j:sum(F4(a)*v[j] for a,v in zip(c,W)) for j in W[0]}
    n=1/sqrt(dot(Y,Y)); x={j:F4(n)*y for j,y in Y.items()}; Y=None; Ax=app(x); P=None; old=9.
    for q in range(its):
        th=dot(x,Ax); r={j:Ax[j]-F4(th)*x[j] for j in x}; nr=sqrt(dot(r,r)); r={j:v/F4(nr+1e-30) for j,v in r.items()}; Ar=app(r); W,AW=[x,r],[Ax,Ar]
        if P is not None: W.append(P[0]); AW.append(P[1])
        G1=np.array([[dot(v,w) for w in W] for v in W]); G2=np.array([[dot(v,w) for w in AW] for v in W]); e,U=np.linalg.eigh(G1); ke=e>1e-6; B=U[:,ke]/np.sqrt(e[ke]); la,Yy=np.linalg.eigh(B.T@(G2+G2.T)@B/2); c=B@Yy[:,-1]; c0=c.copy(); c0[0]=0; sc=np.linalg.norm(c0)+1e-30
        P=(lin(c0/sc,W),lin(c0/sc,AW)) if its>1 else None; x=lin(c,W); Ax=lin(c,AW) if q<its-1 else None; th=float(la[-1])
        if q==its-1: break
        if abs(th-old)<tol: break
        old=th
    return th,x,sum(map(len,V.values()))
if __name__=='__main__':
    ns=[int(c) for c in sys.argv[1]]; wd=sys.argv[2]; i=wd.index('o'); g=wd.count('o'); U,L,cut,bonds=halves(ns,wd[:i]+'o'+''.join('C' if c=='o' else c for c in wd[i+1:]))
    rc=float(os.environ['R']) if 'R' in os.environ else balance(Half(U,cut,bonds,1.)); U,L,cut,bonds=halves(ns,wd); H=Half(U,cut,bonds,rc); lg('half: legs',H.n,'bonds',g,'rc %.5f'%rc); o=Lean(H,[rc]*g,g); CT,CE=forms(o,0); i0=o.idx[0][('N'*g,0)]; ups={}
    Y0={j:np.eye(n,dtype=F4) for j,n in o.mul.items()}; Gst=o.gram(Y0); lg('first Gram matrix')
    if 'G0' in os.environ: z=np.load(os.environ['G0']); Gst=None
    for sg in [int(x) for x in os.environ.get('SIGNS','1,-1').split(',')]:
        G=Gst if Gst is not None else {k:z['G%d_%d'%(sg,k)] for k in o.names}; Y=Y0; up=9.; rounds=int(os.environ.get('ROUNDS','12'))
        for r in range(rounds):
            a,b=-.5,1.
            for _ in range(40):
                t=(a+b)/2; a,b=(a,t) if bestsym(G,{k:t*CT[k]+sg*CE[k] for k in CT},o.Pi,i0)[0]<=0 else (t,b)
            t=b; _,M,l=bestsym(G,{k:t*CT[k]+sg*CE[k] for k in CT},o.Pi,i0); lam,Y,nk=top(o,M,l,Y,int(os.environ.get('ITS','5')),2e-3*abs(t)); u=t+max(lam,0)/.7
            if u<up:
                up=u
                if 'OUT' in os.environ: np.savez(os.environ['OUT']+'/cert_%s_%s_%d.npz'%(sys.argv[1],wd,sg),t=t,lam=lam,rc=rc,l=l,**{'M%d'%k:m for k,m in M.items()},**{'G%d_%d'%(sg,k):m for k,m in G.items()})
            lg('  sign',sg,'round',r,'t(lower for the method) %.5f'%t,'top %.6f'%lam,'upper about %.5f'%u,'Kraus',nk)
            if lam<.012*abs(t) and r>1: break
            if r<rounds-1: w=max(.15,1./(r+2)); gg=o.gram(Y); G={k:(1-w)*G[k]+w*gg[k] for k in G}
        ups[sg]=(up,t); lg('PARTIAL sign',sg,'t <= %.5f'%up,'limit %.5f'%t)
    if len(ups)==2: lg('RESULT big',sys.argv[1],wd,'legs of a half',H.n,'E in [-%.5f, %.5f] T'%(ups[1][0],ups[-1][0]),'f <= %.5f'%F(ups[1][0],ups[-1][0]),'(limit %.5f)'%F(ups[1][1],ups[-1][1]))
    else: lg('RESULT big',sys.argv[1],wd,'one sign',ups)
