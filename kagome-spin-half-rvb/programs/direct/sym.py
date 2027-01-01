"""Mirror-symmetric certificate from ONE half with the right signs. Lower half: T_L[w] = phi_w D T_U[w] D^+, D diagonal, phi_w = i^(#m - #t). usage: sym.py ROWS WORD ...
env ROUNDS, R1 (weights of the other bonds), V. One application of the map per step (conjugate gradients on the largest eigenvalue)."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from pair import *
def signs(o):
    """C~ = diag(C) Pi : form in (U index) x (U index) for equal halves"""
    Pi={}
    for k,L in o.ops.items():
        n=len(L); S=np.zeros((n,n)); ref=None
        for i,((typ,al),A) in enumerate(L):
            q=o.idx[k][(tr(typ),al)]; B=L[q][1]; sg=[]
            for (j,jp) in sorted(A):
                x=sqrt((j+1)/(jp+1))*A[j,jp].T; y=B[jp,j]; nx=float((x**2).sum()); sg.append(0 if nx<1e-8 else float((x*y).sum())/nx)
            sg=np.array(sg); assert np.allclose(abs(sg[sg!=0]),1,atol=2e-2),(typ,sg); sg=np.round(sg)
            if ref is None: ref=sg
            c=[a*b for a,b in zip(sg,ref) if a*b]; assert abs(sum(c))==len(c),(typ,'phases'); d=typ.count('m')-typ.count('t'); ph=1 if d in (0,1,-3,4,-4) else -1
            S[i,q]=c[0]*ph
        Pi[k]=S
    return Pi
def bestsym(G,C,Pi,i0):
    M={}; val=0.; l=None
    for k in G:
        a,ai=psd_pow(G[k],.5),psd_pow(G[k],-.5); K=a@(np.diag(C[k])@Pi[k])@a
        if k==0: f=a[:,i0]/np.linalg.norm(a[:,i0]); K=(K+K.T)/2; c0=f@K@f; x=K@f-.5*c0*f; K=K-np.outer(x,f)-np.outer(f,x); l=ai@x; val-=c0
        U,sv,Vt=np.linalg.svd(K); val+=sv.sum(); M[k]=ai@((U*sv)@U.T+(Vt.T*sv)@Vt)@ai/2      # both sides must majorise: |K| and |K^T|, equal for symmetric and antisymmetric K
    return val,M,l
def stack(o):
    """all operators of one rank and one pair (j,j') in one array; frees the separate ones"""
    o.st={}
    for k,L in o.ops.items():
        o.st[k]={}
        for x in list(L[0][1]): o.st[k][x]=np.stack([A.pop(x) for _,A in L])
def ptop(o,M,l,Y,its,tol):
    J=o.mul; Lj={j:np.tensordot(l.astype(F4),o.st[0][j,j],1) for j in J}; Lj={j:(x+x.T)/2 for j,x in Lj.items()}; CH=int(os.environ.get('OPCH','8'))
    fac={}
    for k,m in M.items(): e,U=np.linalg.eigh((m+m.T)/2); ke=e>max(1e-7,KT*e[-1]); fac[k]=(U[:,ke]*np.sqrt(e[ke])).T.astype(F4)      # rows: Kraus operators
    def app(Y):
        Z={}
        for j in J: x=Lj[j]@Y[j]; Z[j]=-x-x.T
        for k,V in fac.items():
            for (j,jp),a in o.st[k].items():
                n,p,q=a.shape
                for c in range(0,len(V),CH):
                    B=np.tensordot(V[c:c+CH],a,1); X=(B.reshape(-1,q)@Y[jp]).reshape(-1,p,q)
                    for x,y in zip(X,B): Z[j]+=x@y.T
        return {j:(z+z.T)/2 for j,z in Z.items()}
    dot=lambda x,y:sum((j+1)*float((x[j]*y[j]).sum(dtype=float)) for j in x); lin=lambda c,V:{j:sum(F4(a)*v[j] for a,v in zip(c,V)) for j in V[0]}
    n=1/sqrt(dot(Y,Y)); x={j:F4(n)*y for j,y in Y.items()}; Ax=app(x); P=None; old=9.
    for q in range(its):
        th=dot(x,Ax); r={j:Ax[j]-F4(th)*x[j] for j in x}; nr=sqrt(dot(r,r))
        if nr<1e-7: break
        r={j:v/F4(nr) for j,v in r.items()}; Ar=app(r); V,AV=[x,r],[Ax,Ar]
        if P is not None: V.append(P[0]); AV.append(P[1])
        G1=np.array([[dot(v,w) for w in V] for v in V]); G2=np.array([[dot(v,w) for w in AV] for v in V]); e,U=np.linalg.eigh(G1); ke=e>1e-6; W=U[:,ke]/np.sqrt(e[ke]); la,Yy=np.linalg.eigh(W.T@(G2+G2.T)@W/2); c=W@Yy[:,-1]; c0=c.copy(); c0[0]=0; s=np.linalg.norm(c0)+1e-30
        P=(lin(c0/s,V),lin(c0/s,AV)); x,Ax=lin(c,V),lin(c,AV); th=float(la[-1])
        if abs(la[-1]-old)<tol: break
        old=la[-1]
    return th,x
def gram_st(o,Y):
    G={}; nn=sum((j+1)*float((y**2).sum()) for j,y in Y.items())
    for k,S in o.st.items():
        g=0
        for (j,jp),a in S.items():
            n,p,q=a.shape; X=np.stack([Y[j]@b for b in (a.reshape(-1,q)@Y[jp]).reshape(n,p,q)]); g=g+(j+1)*(X.reshape(n,-1)@a.reshape(n,-1).T).astype(float)
        G[k]=(g+g.T)/2/nn
    return G
def edge_sym(o,Pi,sign,rounds=12,its=8,verbose=False,log=print):
    CT,CE=forms(o,0); i0=o.idx[0][('N'*o.g,0)]; Y={j:np.eye(n,dtype=F4) for j,n in o.mul.items()}; G=gram_st(o,Y); up=9.; keep=None
    for r in range(rounds):
        a,b=0.,1.
        for _ in range(40):
            t=(a+b)/2; v=bestsym(G,{k:t*CT[k]+sign*CE[k] for k in CT},Pi,i0)[0]
            if v<=0: b=t
            else: a=t
        t=b; _,M,l=bestsym(G,{k:t*CT[k]+sign*CE[k] for k in CT},Pi,i0); lam,Y=ptop(o,M,l,Y,its,2e-3*t); u=t+max(lam,0)/.7
        if u<up: up=u; keep=(t,lam,M,l)
        if verbose: log('      round',r,'t(lower) %.5f'%t,'top %.6f'%lam,'upper about %.5f'%u,'t %.0f rss %d'%(time.time()-T0,rs()))
        if lam<.012*t and r>1: break
        w=max(.15,1./(r+2)); g=gram_st(o,Y); G={k:(1-w)*G[k]+w*g[k] for k in G}
    return t,up,keep
T0=time.time(); KT=float(os.environ.get('KTOL','1e-4'))
if __name__=='__main__':
    ns=[int(c) for c in sys.argv[1]]; vb=os.environ.get('V')=='1'; lg=lambda *a:print(*a,flush=True)
    for wd in sys.argv[2:]:
        t0=time.time(); i=wd.index('o'); U,L,cut,bonds=halves(ns,wd[:i]+'o'+''.join('C' if c=='o' else c for c in wd[i+1:])); rc=balance(Half(U,cut,bonds,1.)); U,L,cut,bonds=halves(ns,wd); rcs=[rc]+[float(os.environ.get('R1',rc))]*(len(bonds)-1); H=Half(U,cut,bonds,rc); o=Ops(H,rcs,log=lg); Pi=signs(o); stack(o)
        r=[edge_sym(o,Pi,sg,int(os.environ.get('ROUNDS','12')),int(os.environ.get('ITS','8')),vb,lg) for sg in (1,-1)]
        lg('RESULT sym',sys.argv[1],wd,'legs of a half',H.n,'rc %.4f'%rc,'E in [-%.5f, %.5f] T, limit of the method (%.5f %.5f)'%(r[0][1],r[1][1],r[0][0],r[1][0]),'f <= %.4f (%.4f)'%(F(r[0][1],r[1][1]),F(r[0][0],r[1][0])),'t %.0f rss %d'%(time.time()-t0,rs()))
