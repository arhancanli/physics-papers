"""Window bound for ANY number of holes in the two-leg t-J ladder (floating point search).
H_L - E_L(0) >= eps * N_h for all even L, all N_h.  Undoped stretches of >= k-1 rungs are replaced by end
operators Y, Y' and a constant kappa (reflection bound), shorter ones are kept.  X: telescoping operator on k-1 rungs.
Rung basis: 0 empty; 1,2 bonding up,down; 3,4 antibonding up,down; 5 singlet; 6,7,8 triplet +,0,-."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, scipy.optimize as so, sys, time, resource, argparse, itertools
NHR=np.array([2,1,1,1,1,0,0,0,0]); SZR=np.array([0,1,-1,1,-1,0,2,0,-2]); PR=np.array([0,0,0,1,1,0,1,1,1]); FR=np.array([1,-1,-1,-1,-1,1,1,1,1])
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576
def guard(lim=275):
    if peak()>lim and not BIG: print('STOP: memory',peak()); sys.exit(77)
import os
BIG=os.environ.get('BIGMEM')=='1';COR=12
def rungops():
    a=[np.zeros((3,3)),np.zeros((3,3))]; a[0][0,1]=1; a[1][0,2]=1
    f=np.diag([1.,-1,-1]); I=np.eye(3); c=[[np.kron(a[s],I) for s in (0,1)],[np.kron(f,a[s]) for s in (0,1)]]
    U=np.zeros((9,9)); r=2**-.5; ix=lambda p,q:3*p+q
    U[ix(0,0),0]=1
    for s in (1,2): U[ix(s,0),s]=r;U[ix(0,s),s]=r;U[ix(s,0),2+s]=r;U[ix(0,s),2+s]=-r
    U[ix(1,2),5]=r;U[ix(2,1),5]=-r;U[ix(1,1),6]=1;U[ix(1,2),7]=r;U[ix(2,1),7]=r;U[ix(2,2),8]=1
    c=[[U.T@x@U for x in l] for l in c]; n=[sum(x.T@x for x in l) for l in c]
    Sz=[.5*(l[0].T@l[0]-l[1].T@l[1]) for l in c]; Sp=[l[0].T@l[1] for l in c]
    return c,n,Sz,Sp
C,NN,SZ,SP=rungops(); F=np.diag(FR.astype(float))
def models(t,tr,Jl,Jr):
    hr=-tr*sum(C[0][s].T@C[1][s]+C[1][s].T@C[0][s] for s in (0,1))
    xr=Jr*(SZ[0]@SZ[1]+.5*(SP[0]@SP[1].T+SP[0].T@SP[1])-.25*NN[0]@NN[1])
    hl=np.zeros((81,81)); xl=np.zeros((81,81))
    for l in (0,1):
        for s in (0,1):
            h=np.kron(C[l][s].T@F,C[l][s]); hl-=t*(h+h.T)
        xl+=Jl*(np.kron(SZ[l],SZ[l])+.5*(np.kron(SP[l],SP[l].T)+np.kron(SP[l].T,SP[l]))-.25*np.kron(NN[l],NN[l]))
    for m in (hr,xr,hl,xl): m[abs(m)<1e-13]=0
    return hr,xr,hl,xl
class Sec:
    """all states of m rungs with given holes, 2Sz, parity"""
    def __init__(s,m,nh,sz,p):
        d=np.zeros((1,0),int); q=np.zeros((1,3),int)
        for i in range(m):
            r=m-1-i; d=np.hstack([np.repeat(d,9,0),np.tile(np.arange(9),len(d))[:,None]])
            q=np.repeat(q,9,0)+np.tile(np.stack([NHR,SZR,PR],1),(len(q),1))
            ok=(q[:,0]<=nh)&(q[:,0]+2*r>=nh)&(abs(q[:,1]-sz)<=2*r); d=d[ok];q=q[ok]
        ok=q[:,2]%2==p; s.d=d[ok]; s.m=m; s.w=9**np.arange(m)[::-1]; s.key=s.d@s.w; s.n=len(s.key)
    def find(s,key):
        i=np.searchsorted(s.key,key); i=np.minimum(i,s.n-1); assert (s.key[i]==key).all(); return i
def two(sec,i,j,op,w=None,string=False,to=None):
    """sparse matrix of a two-rung (i,j) or one-rung (j None) operator with diagonal weight w"""
    to=to or sec; R=[];Co=[];V=[]; o,inn=np.nonzero(op); v=op[o,inn]
    pin=sec.d[:,i]*9+sec.d[:,j] if j is not None else sec.d[:,i]
    sg=np.prod(FR[sec.d[:,i+1:j]],1) if string else np.ones(sec.n)
    for a,b,x in zip(o,inn,v):
        ids=np.nonzero(pin==b)[0]
        if w is not None: ids=ids[w[ids]!=0]
        if not len(ids): continue
        k=sec.key[ids].copy()
        if j is not None: k+=(a//9-b//9)*sec.w[i]+(a%9-b%9)*sec.w[j]
        else: k+=(a-b)*sec.w[i]
        R.append(to.find(k));Co.append(ids);V.append(x*sg[ids]*(1 if w is None else w[ids]))
    if not R: return sp.csr_matrix((to.n,sec.n))
    return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(Co))),shape=(to.n,sec.n))
def ring(L,nh,par):
    hr,xr,hl,xl=models(*par); best=9e9
    for p in (0,1):
        s=Sec(L,nh,nh%2,p)
        if s.n==0: continue
        H=sum(two(s,i,None,hr+xr) for i in range(L))+sum(two(s,i,i+1,hl+xl) for i in range(L-1))
        b=np.zeros((81,81))
        for l in (0,1):
            for q in (0,1): h=np.kron(F@C[l][q],C[l][q].T); b-=par[0]*(h+h.T)
        H=H+two(s,0,L-1,xl)+two(s,0,L-1,np.where(abs(b)<1e-13,0,b),string=True)
        assert abs(H-H.T).max()<1e-12
        e=np.linalg.eigvalsh(H.toarray())[0] if s.n<300 else sl.eigsh(H,1,which='SA',tol=1e-9)[0][0]
        best=min(best,e); guard()
    return best
class Inv:
    """SU(2) invariant operators on m rungs with nh holes: one matrix per (parity, 2S)"""
    def __init__(s,m,nh):
        s.sec={};s.U={};mx=2*m-nh
        for p in (0,1):
            for z in range(-mx,mx+1,2):
                q=Sec(m,nh,z,p)
                if q.n: s.sec[z,p]=q
            for S in range(mx%2,mx+1,2):
                if (S,p) not in s.sec: continue
                q=s.sec[S,p]; up=s.sec.get((S+2,p))
                if up: 
                    Sp=sum(two(q,i,None,SP[0]+SP[1],to=up) for i in range(m)).toarray(); w,v=np.linalg.eigh(Sp.T@Sp); u=v[:,w<1e-8]
                else: u=np.eye(q.n)
                if u.shape[1]==0: continue
                s.U[S,p]={S:u}
                for z in range(S,-S,-2):
                    lo=s.sec[z-2,p]; Sm=sum(two(s.sec[z,p],i,None,(SP[0]+SP[1]).T,to=lo) for i in range(m)); u=Sm@u/np.sqrt((S+z)*(S-z+2)/4); s.U[S,p][z-2]=u
        s.keys=list(s.U); s.sh=[s.U[q][q[0]].shape[1] for q in s.keys]; s.size=sum(a*a for a in s.sh)
    def split(s,x):
        o=0;r={}
        for q,a in zip(s.keys,s.sh): y=x[o:o+a*a].reshape(a,a); r[q]=(y+y.T)/2/np.sqrt(q[0]+1); o+=a*a
        return r
    def block(s,xs,z,p): return sum(s.U[q][z]@xs[q]@s.U[q][z].T for q in s.keys if q[1]==p and z in s.U[q])
    def grad(s,G):
        out=[]
        for q,a in zip(s.keys,s.sh):
            g=np.zeros((a,a))
            for z,u in s.U[q].items():
                if (z,q[1]) in G: g+=u.T@G[z,q[1]]@u
            out.append(((g+g.T)/2/np.sqrt(q[0]+1)).ravel())
        return np.concatenate(out)
def spinsplit(q,nh,p,k,V):
    """split a mirror block into blocks of fixed total spin (type strings are conserved by S^2)"""
    from scipy.sparse.csgraph import connected_components
    z=nh%2; up=Sec(k,nh,z+2,p); S2=sp.identity(q.n)*(z/2*(z/2+1))
    if up.n: Sp=sum(two(q,i,None,SP[0]+SP[1],to=up) for i in range(k)); S2=S2+Sp.T@Sp
    A=(V.T@S2@V).tocsr(); A.eliminate_zeros(); n,lab=connected_components(A,directed=False); o=np.argsort(lab,kind='stable'); cut=np.searchsorted(lab[o],np.arange(n+1)); R={}
    for c in range(n):
        I=o[cut[c]:cut[c+1]]; w,u=np.linalg.eigh(A[I][:,I].toarray()); S=np.rint(np.sqrt(4*w+1)-1).astype(int)
        for v in np.unique(S): R.setdefault(v,[]).append((I,u[:,S==v]))
    out=[]
    for v in sorted(R):
        r=[];c=[];x=[];j=0
        for I,u in R[v]: m=u.shape[1]; r.append(np.repeat(I,m)); c.append(np.tile(np.arange(j,j+m),len(I))); x.append(u.ravel()); j+=m
        Q=sp.csr_matrix((np.concatenate(x),(np.concatenate(r),np.concatenate(c))),shape=(V.shape[1],j)); W=(V@Q).tocsr(); W.data[abs(W.data)<1e-14]=0; W.eliminate_zeros(); out.append(W)
    return out
class Kappa:
    """min over N in Ns of E_open(N; -Y at both ends) - N*e0, undoped"""
    def __init__(s,par,b,Ns,e0=None):
        hr,xr,hl,xl=models(*par); s.r=xr[5:,5:]; q=[9*i+j for i in range(5,9) for j in range(5,9)]; s.b2=xl[np.ix_(q,q)].reshape(4,4,4,4)
        s.b=b; s.Ns=Ns; s.v={}
        if e0 is None: e0=(s.low(8)[0]-s.low(6)[0])/2
        s.e0=e0
    def low(s,N,Y=None):
        sh=(4,)*N; b=s.b; Yr=None
        if Y is not None:
            pm=list(range(b))[::-1]; T=Y.reshape((4,)*2*b); Yr=T.transpose(pm+[b+i for i in pm]).reshape(4**b,4**b)
        rr=np.kron(s.r,np.eye(4)); B=s.b2.reshape(16,16)
        def mv(v):
            v=v.ravel(); o=np.zeros_like(v)
            for i in range(N-1): x=v.reshape(4**i,16,-1); o+=np.einsum('ab,ibj->iaj',B+rr+(np.kron(np.eye(4),s.r) if i==N-2 else 0),x,optimize=True).ravel()
            if Y is not None: o-=(Y@v.reshape(4**b,-1)).ravel()+(v.reshape(-1,4**b)@Yr.T).ravel()
            return o
        D=4**N
        if N<=4: w,u=np.linalg.eigh(np.array([mv(e) for e in np.eye(D)])); e,v=w[0],u[:,0]
        else:
            w,u=sl.eigsh(sl.LinearOperator((D,D),matvec=mv,dtype=float),1,which='SA',v0=s.v.get(N),tol=1e-9); e,v=w[0],u[:,0]
        s.v[N]=v; return e,v
    def __call__(s,Y,beta):
        es=[];gs=[];b=s.b;pm=list(range(b))[::-1]
        for N in s.Ns:
            e,v=s.low(N,Y); es.append(e-N*s.e0); a=v.reshape(4**b,-1); g=a@a.T; c=v.reshape(-1,4**b); h=(c.T@c).reshape((4,)*2*b).transpose(pm+[b+i for i in pm]).reshape(4**b,4**b); gs.append(-(g+h))
        es=np.array(es); w=np.exp(-beta*(es-es.min())); k=es.min()-np.log(w.sum())/beta; w/=w.sum(); s.es=es
        return k,sum(x*g for x,g in zip(w,gs))
def far(d):
    """two hole rungs at distance 2 or more"""
    h=d<5; return (h.shape[1]-1-h[:,::-1].argmax(1)-h.argmax(1))>=2
class Win:
    def __init__(s,k,b,par,nhs,Ns,d1=0.,d3=0.,e0=None,xmax=99,d2=0.,d4=0.):
        s.k=k;s.b=b;s.par=par;s.K=Kappa(par,b,Ns,e0);e0=s.K.e0;hr,xr,hl,xl=models(*par);s.inv={h:Inv(k-1,h) for h in range(1,min(max(nhs),2*k-2,xmax)+1)};s.Yi=Inv(b,0)
        s.off={};o=0
        for h,v in s.inv.items(): s.off[h]=o;o+=v.size
        s.oY=o;s.size=o+s.Yi.size;s.S=[];s.ref=None
        s.yst={zp:(q.d-5)@(4**np.arange(b)[::-1]) for zp,q in s.Yi.sec.items()}
        for nh in nhs:
            for p in (0,1):
                q=Sec(k,nh,nh%2,p)
                if q.n==0: continue
                und=q.d>=5; P={}
                ex=np.zeros((q.n,k-1));ru=np.zeros((q.n,k));dg=np.zeros(q.n);eL=np.zeros(q.n,bool);eR=np.zeros(q.n,bool)
                for pat in np.unique(und,axis=0):
                    m=(und==pat).all(1);hp=np.nonzero(~pat)[0]
                    dg[m]-=e0*len(hp)/k
                    for i in range(k-1):
                        if not(pat[i] and pat[i+1]): ex[m,i]=1/(k-1)
                    for a,c in zip(hp[:-1],hp[1:]):
                        N=c-a-1
                        if N>0:
                            w=1/(k-1-N);dg[m]-=w*N*e0;ru[np.ix_(m,range(a+1,c))]=w
                            for i in range(a+1,c-1): ex[m,i]=w
                    if len(hp)==1 and hp[0]==0: eL|=m
                    if len(hp)==1 and hp[0]==k-1: eR|=m
                    if nh==1: dg[m]-=d1*{k//2:.5,(k-1)//2:.5}.get(hp[0],0)*(2 if k%2 else 1)
                    if nh>=3: dg[m]-=d3*nh/k
                mid=NHR[q.d][:,sorted({k//2,(k-1)//2})].mean(1); dg-=d2*mid if nh!=2 else d4*mid*far(q.d)
                M=sum(two(q,i,i+1,hl)/(k-1)+two(q,i,i+1,xl,ex[:,i]) for i in range(k-1))+sum(two(q,i,None,hr)/k+two(q,i,None,xr,ru[:,i]) for i in range(k))+sp.diags(dg)
                M.eliminate_zeros(); assert abs(M-M.T).max()<1e-12
                # mirror
                nf=(FR[q.d]<0).sum(1);sg=1-2*((nf*(nf-1)//2)%2);mi=q.find(q.d[:,::-1]@q.w);V=[]
                I=np.arange(q.n);two_=I<mi;fx=I==mi
                assert abs(sp.diags(sg.astype(float))@M[mi][:,mi]@sp.diags(sg.astype(float))-M).max()<1e-12
                for s_ in (1,-1):
                    a=I[two_];f=I[fx&(sg==s_)];na=len(a);nb=len(f)
                    V.append(sp.csr_matrix((np.r_[np.full(na,2**-.5),s_*sg[a]*2**-.5,np.ones(nb)],(np.r_[a,mi[a],f],np.r_[np.arange(na),np.arange(na),na+np.arange(nb)])),shape=(q.n,na+nb)))
                V=[w for v in V if v.shape[1] for w in spinsplit(q,nh,p,k,v)]
                XL=[];
                for r in range(9):
                    for side in (0,1):
                        ids=np.nonzero(q.d[:,-1 if side==0 else 0]==r)[0]
                        h=nh-NHR[r]
                        if len(ids)==0 or h<=0 or h not in s.inv: continue
                        XL.append((ids,h,((nh%2)-SZR[r],(p-PR[r])%2),1-2*side))
                YL=[]
                for E,sl_ in ((eL,0),(eR,1)):
                    ids=np.nonzero(E)[0]
                    if not len(ids): continue
                    yd=q.d[ids][:,1:b+1] if sl_==0 else q.d[ids][:,k-1-b:k-1][:,::-1]
                    y=(yd-5)@(4**np.arange(b)[::-1]);rest=q.key[ids]-(yd@(q.w[1:b+1] if sl_==0 else q.w[k-1-b:k-1][::-1]))
                    for z in np.unique(rest): m=rest==z;YL.append((ids[m],y[m]))
                s.S.append(dict(nh=nh,p=p,M=M,V=V,XL=XL,YL=YL,end=(eL|eR).astype(float),n=q.n,skip=False))
        guard()
    def Ymat(s,yy):
        b=s.b;Y=np.zeros((4**b,4**b))
        for zp,i in s.yst.items(): Y[np.ix_(i,i)]=s.Yi.block(yy,*zp)
        return Y
    def fg(s,x,beta,full=False,grad=True):
        xs={h:s.inv[h].split(x[s.off[h]:s.off[h]+s.inv[h].size]) for h in s.inv};Y=s.Ymat(s.Yi.split(x[s.oY:]));kap,gK=s.K(Y,beta*4);k=s.k
        cache={};GX={h:{} for h in s.inv};GY=np.zeros_like(Y);gk=0.;Z=0.;lows=[]
        ref=s.ref if s.ref is not None else 0.
        for S in s.S:
            if S['skip'] and not full: continue
            if 'VX' not in S: S['VX']=[[V[ids] for ids,_,_,_ in S['XL']] for V in S['V']];S['VY']=[[V[ids] for ids,_ in S['YL']] for V in S['V']]
            for ids,h,zp,sg in S['XL']:
                if (h,zp) not in cache: cache[h,zp]=s.inv[h].block(xs[h],*zp)
            f=k/S['nh'];mn=9
            for iv,V in enumerate(S['V']):
                if V.shape[1]==0: continue
                A=(V.T@((S['M']+sp.diags(kap/2*S['end']))@V)).toarray()
                for (ids,h,zp,sg),r in zip(S['XL'],S['VX'][iv]):
                    if r.nnz: A+=sg*(r.T@(r.T@cache[h,zp]).T)
                for (ids,y),r in zip(S['YL'],S['VY'][iv]):
                    if r.nnz: A+=r.T@(r.T@Y[np.ix_(y,y)]).T
                w,u=np.linalg.eigh((A+A.T)/2);del A;w=w*f;mn=min(mn,w[0])
                if s.ref is None: ref=s.ref=w[0]
                e=np.exp(np.minimum(-beta*(w-ref),600));Z+=e.sum();c=e>1e-10*max(e.max(),Z*1e-2)
                if grad and c.any():
                    R=V@(u[:,c]*np.sqrt(e[c]*f));gk+=.5*(S['end'][:,None]*R*R).sum()
                    for ids,h,zp,sg in S['XL']: g=R[ids];g=sg*(g@g.T);GX[h][zp]=GX[h][zp]+g if zp in GX[h] else g
                    for ids,y in S['YL']: g=R[ids];GY[np.ix_(y,y)]+=g@g.T
                    del R
            lows.append((mn,S['nh'],S['p']));S['low']=mn
        guard();val=ref-np.log(Z)/beta;s.lows=sorted(lows);s.kap=kap;s.true=s.lows[0][0]
        if s.best is None or s.true>s.best[0]: 
            if full or not any(S['skip'] for S in s.S): s.best=(s.true,x.copy())
        s.ref=val
        if not grad: return val
        GY+=gk*gK;G=[s.inv[h].grad(GX[h]) if GX[h] else np.zeros(s.inv[h].size) for h in s.inv]
        G.append(s.Yi.grad({zp:GY[np.ix_(i,i)] for zp,i in s.yst.items()}))
        return -val,-np.concatenate(G)/Z
    best=None
def solve(W,x=None,betas=(20,60,200,600),it=80,tmax=200):
    t0=time.time();x=np.zeros(W.size) if x is None else x
    for be in betas:
        W.ref=None;W.fg(x,be,full=True,grad=False)
        for S in W.S: S['skip']=S['low']>W.true+22/be+.02
        try:
            def cb(z):
                if time.time()-t0>tmax: raise StopIteration
            last={'n':0}
            def f(z): 
                last['n']+=1;every=last['n']%10==0;r=W.fg(z,be,full=every);last['x']=z.copy()
                if every:
                    for S in W.S: S['skip']=S['low']>W.true+22/be+.02
                if time.time()-t0>tmax: raise TimeoutError
                return r
            r=so.minimize(f,x,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxcor=COR,maxfun=it*2));x=r.x;n=r.nfev
        except TimeoutError: x=last['x'];n=-1
        W.fg(x,be,full=True,grad=False)
        if any(S['skip'] and S['low']<W.true+3/be for S in W.S): print('  a skipped sector is close: taken back',flush=True)
        print('beta %5d evals %4d eps %.5f kappa %.5f lows %s  t %.0fs peak %.0f MB'%(be,n,W.true,W.kap,' '.join('%d%s:%.4f'%(h,'+-'[p],e) for e,h,p in W.lows[:6]),time.time()-t0,peak()),flush=True)
        if time.time()-t0>tmax: break
    return x
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('cmd');a.add_argument('--k',type=int,default=4);a.add_argument('--b',type=int,default=2);a.add_argument('--par',type=float,nargs=4,default=[1,1,.4,.8])
    a.add_argument('--nhs',default='');a.add_argument('--Nmax',type=int,default=6);a.add_argument('--d1',type=float,default=0);a.add_argument('--d3',type=float,default=0);a.add_argument('--d2',type=float,default=0);a.add_argument('--d4',type=float,default=0);a.add_argument('--L',type=int,default=6);a.add_argument('--it',type=int,default=80);a.add_argument('--tmax',type=float,default=200);a.add_argument('--out');a.add_argument('--init');a.add_argument('--big',action='store_true');a.add_argument('--ds',default='');a.add_argument('--xmax',type=int,default=99);a.add_argument('--cor',type=int,default=12);a.add_argument('--betas',default='20,60,200,600');o=a.parse_args();BIG=BIG or o.big;COR=o.cor
    if o.cmd=='ring':
        E=[ring(o.L,h,o.par) for h in range(0,5)];print('ring',o.L,o.par,'E0 %.6f'%E[0],'E(n)-E0:',' '.join('%d:%.5f'%(h,E[h]-E[0]) for h in range(1,5)),'per hole',' '.join('%.5f'%((E[h]-E[0])/h) for h in range(1,5)),'peak %.0f'%peak())
    else:
        nhs=[int(c) for c in o.nhs.split(',')] if o.nhs else list(range(1,2*o.k+1));t=time.time()
        W=Win(o.k,o.b,o.par,nhs,list(range(o.k-1,o.Nmax+1)),o.d1,o.d3,xmax=o.xmax,d2=o.d2,d4=o.d4);print('k',o.k,'b',o.b,'par',o.par,'nhs',nhs,'d1',o.d1,'d3',o.d3,'params',W.size,'e0 %.7f'%W.K.e0,'max block',max(v.shape[1] for S in W.S for v in S['V']),'setup %.1fs'%(time.time()-t),flush=True)
        if o.cmd=='grad':
            r=np.random.default_rng(1);x=.05*r.normal(size=W.size);v=r.normal(size=W.size);v/=np.linalg.norm(v);W.ref=None;W.fg(x,20.);f,g=W.fg(x,20.);h=1e-4;print('gradient test',(W.fg(x+h*v,20.)[0]-W.fg(x-h*v,20.)[0])/2/h,g@v)
        x=None
        if o.init: x=np.load(o.init,allow_pickle=False)['x'].astype(float)
        ds=[(tuple(float(c) for c in z.split(','))+(0.,0.))[:4] for z in o.ds.split(';')] if o.ds else [(o.d1,o.d3,o.d2,o.d4)]; old=(o.d1,o.d3,o.d2,o.d4); e0=W.K.e0
        for j,(d1,d3,d2,d4) in enumerate(ds):
            for S in W.S:
                q=Sec(o.k,S['nh'],S['nh']%2,S['p']); u=np.zeros(q.n)
                if S['nh']==1: hp=(q.d<5).argmax(1); c={o.k//2,(o.k-1)//2}; u=-(d1-old[0])*sum((hp==z)/len(c) for z in c)
                if S['nh']>=3: u=np.full(q.n,-(d3-old[1])*S['nh']/o.k)
                mid=NHR[q.d][:,sorted({o.k//2,(o.k-1)//2})].mean(1); u=u-((d2-old[2])*mid if S['nh']!=2 else (d4-old[3])*mid*far(q.d))
                S['M']=S['M']+sp.diags(u)
            old=(d1,d3,d2,d4); W.best=None
            x=solve(W,x,betas=tuple(int(c) for c in o.betas.split(',')) if j==0 else (200,600,1500),it=o.it,tmax=o.tmax); x=W.best[1]; print('BEST k %d b %d par %s d1 %.3f d3 %.3f d2 %.3f d4 %.3f eps %.6f kappa %.5f'%(o.k,o.b,o.par,d1,d3,d2,d4,W.best[0],W.kap),flush=True)
            if o.out: np.savez_compressed(o.out%((d1,d3,d2,d4)[:o.out.count('%')]),x=x.astype(np.float32),eps=W.best[0],k=o.k,b=o.b,par=np.array(o.par),d1=d1,d3=d3,d2=d2,d4=d4,e0=e0)
