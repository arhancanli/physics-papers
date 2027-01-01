"""operator test on a closed ring, every hole number: A = H_L - E_L(0) - sum of all translates of g (with X, Y, kappa) must be >= 0; wrong variants must fail"""
import sys; sys.path.insert(0,sys.argv[1]); from tjw import *
L=int(sys.argv[2]);k=int(sys.argv[3]);b=int(sys.argv[4]);par=[1,1,.4,.8];rng=np.random.default_rng(5);hr,xr,hl,xl=models(*par)
e0L=ring(L,0,par)/L
W=Win(k,b,par,list(range(1,2*k+1)),list(range(k-1,7)),0,0,e0=e0L)
x=rng.normal(size=W.size)*.25;xs={h:W.inv[h].split(x[W.off[h]:W.off[h]+W.inv[h].size]) for h in W.inv}
for h in xs:
    for q in xs[h]: xs[h][q]*=.15
Y=W.Ymat(W.Yi.split(x[W.oY:]));K=W.K;es=[K.low(N,Y)[0]-N*e0L for N in range(k-1,8)];kap=min(es);print('kappa by length',' '.join('%.4f'%e for e in es),'used %.4f'%kap)
pw4=4**np.arange(b)[::-1]
def gwin(q,variant):
    """g on rungs 0..k-1 of a ring sector, written again from the formula (one state at a time by patterns)"""
    d=q.d[:,:k];und=d>=5;nh=(~und).sum(1);ex=np.zeros((q.n,k-1));ru=np.zeros((q.n,k));dg=-e0L*nh/k
    for pat in np.unique(und,axis=0):
        m=(und==pat).all(1);hp=np.nonzero(~pat)[0]
        for i in range(k-1):
            if not(pat[i] and pat[i+1]): ex[m,i]=1/(k-1)
        for a,c in zip(hp[:-1],hp[1:]):
            N=c-a-1
            if N:
                w=1/(k-1-N);dg[m]-=w*N*e0L;ru[np.ix_(m,range(a+1,c))]=w
                for i in range(a+1,c-1): ex[m,i]=w
    none=nh==0;one=nh==1
    G=sum(two(q,i,i+1,hl,np.where(none,0,1/(k-1)) if 0 else None)/(k-1)+two(q,i,i+1,xl,ex[:,i]) for i in range(k-1))+sum(two(q,i,None,hr)/k+two(q,i,None,xr,ru[:,i]) for i in range(k))
    L_=one&~und[:,0];R_=one&~und[:,-1];kp=kap+(.3 if variant=='kappa+.3' else 0)
    G=G+sp.diags(dg+kp/2*(L_*1.+R_*1.))
    def emb(cols,mat,keymap,keep):
        """matrix mat on the rungs cols; keymap: key of the small state -> row of mat (-1: not there)"""
        w=q.w[cols];ks=q.d[:,cols]@(9**np.arange(len(cols))[::-1]);rest=q.key-q.d[:,cols]@w;o=np.lexsort((ks,rest));cut=np.r_[0,np.nonzero(np.diff(rest[o]))[0]+1,q.n];R=[];C_=[];V=[]
        for s_,e_ in zip(cut[:-1],cut[1:]):
            I=o[s_:e_];I=I[keep[I]];r=keymap[ks[I]];I=I[r>=0];r=r[r>=0]
            if len(I): B=mat[np.ix_(r,r)];a,c=np.nonzero(abs(B)>1e-14);R.append(I[a]);C_.append(I[c]);V.append(B[a,c])
        return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C_))),shape=(q.n,q.n)) if V else sp.csr_matrix((q.n,q.n))
    ym=np.full(9**b,-1)
    for c in itertools.product(range(5,9),repeat=b): ym[np.array(c)@(9**np.arange(b)[::-1])]=(np.array(c)-5)@pw4
    if variant!='no Y': G=G+emb(list(range(1,b+1)),Y,ym,L_)+emb(list(range(k-2,k-2-b,-1)),Y,ym,R_)
    ob=sum(v.sec[z].n for v in W.inv.values() for z in v.sec);XF=np.zeros((ob,ob));xm=np.full(9**(k-1),-1);o=0
    for h,v in W.inv.items():
        for z,s_ in v.sec.items(): XF[o:o+s_.n,o:o+s_.n]=v.block(xs[h],*z);xm[s_.key]=np.arange(o,o+s_.n);o+=s_.n
    al=np.ones(q.n,bool);X1=emb(list(range(k-1)),XF,xm,al);X2=emb(list(range(1,k)),XF,xm,al)
    return G+(X1 if variant=='X not telescoped' else X1-X2),X1-X2
bh=np.zeros((81,81))
for l in (0,1):
    for s_ in (0,1): h=np.kron(F@C[l][s_],C[l][s_].T);bh-=par[0]*(h+h.T)
bh=np.where(abs(bh)<1e-13,0,bh)
for nh in ([int(v) for v in sys.argv[6].split(',')] if len(sys.argv)>6 else range(1,2*L+1)):
    out=[]
    for p in (0,1):
        q=Sec(L,nh,nh%2,p)
        if q.n==0 or q.n>int(sys.argv[5]): continue
        H=sum(two(q,i,None,hr+xr) for i in range(L))+sum(two(q,i,i+1,hl+xl) for i in range(L-1))+two(q,0,L-1,xl)+two(q,0,L-1,bh,string=True)-sp.identity(q.n)*e0L*L
        # translation: first rung goes to the end, sign (-1)^(n_1 (N-n_1))
        odd=FR[q.d]<0;sg=np.where(odd[:,0]&(odd[:,1:].sum(1)%2==1),-1.,1.);to=q.find(np.hstack([q.d[:,1:],q.d[:,:1]])@q.w);T=sp.csr_matrix((sg,(to,np.arange(q.n))),shape=(q.n,q.n))
        assert abs(T@H@T.T-H).max()<1e-11
        for var in ('right','X not telescoped','kappa+.3','no Y'):
            g,dx=gwin(q,var);S=sp.csr_matrix((q.n,q.n));Z=S
            for _ in range(L): S=T@S@T.T+g;Z=Z+0 if var!='right' else T@Z@T.T+dx
            if var=='right' and abs(Z).max()>1e-11: print('X does not telescope',nh,abs(Z).max())
            A=H-S;out.append((var,np.linalg.eigvalsh(A.toarray())[0] if q.n<400 else sl.eigsh(A+10*sp.identity(q.n),1,which='SA',tol=1e-7)[0][0]-10))
    if out: print('L',L,'k',k,'holes',nh,' '.join('%s: %.5f'%(v,min(e for w,e in out if w==v)) for v in dict.fromkeys(w for w,e in out)),'peak %.0f'%peak(),flush=True)
