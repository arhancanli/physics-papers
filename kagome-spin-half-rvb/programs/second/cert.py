# second-S: certificate of one sign on one half.  Input: file with t, sgn, l, mu, v (M = sum mu v v^T), Z as a matrix product operator (floats) or dense blocks.
# K = tT - sE >= 0 (window mirror symmetric).  G = L Z N + N Z L - sum_rho mu V Z V^T > 0 in every sector 2S_z = m >= 0, rounding bounds a priori.
import sys,os,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from smpo import *
from smpo import _ORD
import scipy.linalg as sl, scipy.linalg.blas as bl
from l1 import mirror,PI
u=2.0**-53
RHO=(67/64)/math.sqrt(2)                # relative error below 2u; singlets have entries +-1 after the change of basis 2^(-1/4) per spin label
gam=lambda n: n*u/(1-n*u)
t1=np.zeros((3,3,3)); t1[0,0,0]=1
for (a,b,sg) in ((1,2,1),(2,1,-1)): t1[a,b,0]+=sg; t1[0,a,b]+=sg; t1[b,0,a]+=sg
TYPE=-np.ones((3,3),int)                # type of the double label at the neighbour's end: M[out,in]
for x in range(6):
    for (o,i) in zip(*np.nonzero(RE[x])): TYPE[o,i]=x
def D3abs(ab):
    t=abs(t1) if ab else t1; return np.einsum('abc,ABC->aAbBcC',t,t)
class Net:                              # exact network of the upper half: legs 0..nA-1 | nA..n-1, closed with a vector on the words
    def __init__(s,kind,hexes,nA):
        s.kind=kind; cell,where,cut,w=window(kind,hexes); up=lambda t: sum(p[1] for p in t)>0; cell={t for t in cell if up(t)}; od=order(kind,hexes,cell=cell)
        s.steps=[]; s.legs=[]; s.cell=cell; done=set(); front=[]; nl=0; s.split=None; cu=np.diag([1.,RHO,RHO]); s.fr=[[]]
        for t in od:
            es=ccw_edges(t); modes=['cut' if e in cut else ('recv' if any(x in done for x in where[e] if x!=t) else 'emit') for e in es]; out=[i for i,e in enumerate(es) if len(where[e])==1 and e not in cut]; mp=[]
            for ab in (0,1):
                A=np.einsum('aAbBcC,xaA,ybB,zcC->xyz',D3abs(ab),*[{'emit':EM,'recv':RE,'cut':cu[None]}[m] for m in modes],optimize=True); m_,nf=tri_map(A,es,modes,out,front); mp.append(m_)
            s.steps.append((mp,bool(out))); s.legs+=[es[i] for i in out]; front=nf; done.add(t); nl+=bool(out); s.fr.append(front)
            if nl==nA and s.split is None: s.split=len(s.steps)
        s.n=nl; s.nA=nA; line=[f for f in (w,edge((1,0),(2,0)),edge((2,0),(3,0))) if f in front]; k=len(front); s.nl=k
        s.perm=np.arange(6**k).reshape([6]*k).transpose([front.index(f) for f in line]).ravel()   # perm[word index] = front index
    def left(s,ab):                     # [types of legs 0..nA-1 | front]
        F=np.ones((1,1))
        for mp,o in s.steps[:s.split]:
            if o: F=np.stack([(mp[ab][x].T@F.T).T if x in mp[ab] else np.zeros((F.shape[0],next(iter(mp[ab].values())).shape[1])) for x in range(6)],1).reshape(F.shape[0]*6,-1)
            else: F=(mp[ab][0].T@F.T).T
        return F
    def right(s,vec,ab):                # [front | types of legs nA..n-1] closed with vec on the words
        F=np.zeros((6**s.nl,1)); F[s.perm,0]=vec
        for mp,o in s.steps[:s.split-1:-1]:
            if o: F=np.stack([mp[ab][x]@F if x in mp[ab] else np.zeros((next(iter(mp[ab].values())).shape[0],F.shape[1])) for x in range(6)],1).reshape(-1,6*F.shape[1])
            else: F=mp[ab][0]@F
        return F
def legs(n):
    lab=np.array([0]); dig=np.zeros((1,0),int)
    for _ in range(n): lab=(lab[:,None]+m2[None]).ravel(); dig=np.concatenate([np.repeat(dig,3,0),np.tile(np.arange(3),len(dig))[:,None]],1)
    return {int(m):np.where(lab==m)[0] for m in np.unique(lab)},dig
def typeidx(do,di):                     # index into the types (first leg slowest), -1 -> 0 entry
    x=np.zeros((len(do),len(di)),int); bad=np.zeros((len(do),len(di)),bool)
    for j in range(do.shape[1]): t=TYPE[do[:,j][:,None],di[:,j][None]]; bad|=t<0; x=x*6+np.maximum(t,0)
    return x,bad
class Words:
    def __init__(s,net):
        s.net=net; s.SA,s.dA=legs(net.nA); s.SB,s.dB=legs(net.n-net.nA); s.F=[net.left(0),net.left(1)]; s.keep=np.where(s.F[1].any(0))[0]; s.F=[x[:,s.keep] for x in s.F]
        s.blk={}; s.dim={}
        for m in range(-net.n,net.n+1):
            p=0; s.blk[m]=[]
            for a in s.SA:
                if m-a in s.SB: z=(len(s.SA[a]),len(s.SB[m-a])); s.blk[m].append((a,m-a,p,z)); p+=z[0]*z[1]
            s.dim[m]=p
        s.iA={(o,i):typeidx(s.dA[s.SA[o]],s.dA[s.SA[i]]) for o in s.SA for i in s.SA}; s.iB={(o,i):typeidx(s.dB[s.SB[o]],s.dB[s.SB[i]]) for o in s.SB for i in s.SB}
        flip=np.array([0,2,1]); s.flip={}; s.sig={}   # rotation by pi: 1 -> 2, 2 -> -1 (keeps every singlet)
        for m in s.blk:                 # position in sector -m of the flipped state
            sg=np.empty(s.dim[m]); n2=lambda d:(-1.0)**(d==2).sum(1); pos=np.empty(s.dim[m],int); pw=lambda d:(d*3**np.arange(d.shape[1])[::-1]).sum(1)
            for (a,b,p,(x,y)) in s.blk[m]:
                pa=np.searchsorted(s.SA[-a],pw(flip[s.dA[s.SA[a]]])); pb=np.searchsorted(s.SB[-b],pw(flip[s.dB[s.SB[b]]])); p2=[c for c in s.blk[-m] if c[0]==-a][0][2]
                pos[p:p+x*y]=(p2+pa[:,None]*y+pb[None]).ravel()
                sg[p:p+x*y]=np.outer(n2(s.dA[s.SA[a]]),n2(s.dB[s.SB[b]])).ravel()
            s.flip[m]=pos; s.sig[m]=sg
    def mat(s,vec,mo,mi,ab=0):          # dense block of sum_k vec_k A_k (ab=1: absolute values)
        R=s.net.right(abs(vec) if ab else vec,ab)[s.keep]; L=s.F[ab]; out=np.zeros((s.dim[mo],s.dim[mi]))
        for (ao,bo,p,(x,y)) in s.blk[mo]:
            for (ai,bi,q,(z,w)) in s.blk[mi]:
                ia,ba=s.iA[(ao,ai)]; ib,bb=s.iB[(bo,bi)]; f=np.where((abs(L[ia.ravel()]).max(0)>0)&(abs(R[:,ib.ravel()]).max(1)>0))[0] if x*z<4000 else np.arange(L.shape[1])
                if len(f)==0: continue
                la=L[ia.ravel()][:,f]; la[ba.ravel()]=0; rb=R[f][:,ib.ravel()]; rb[:,bb.ravel()]=0
                out[p:p+x*y,q:q+z*w]=(la@rb).reshape(x,z,y,w).transpose(0,2,1,3).reshape(x*y,z*w)
        return out
class AbsWord:                          # x -> |A| x for the word matrix with absolute values, sectors mo <- mi
    def __init__(s,W,vec,mo,mi):
        s.W=W; s.mo,s.mi=mo,mi; R=W.net.right(abs(vec),1)[W.keep]; L=W.F[1]; s.t=[]
        for (ao,bo,p,(x,y)) in W.blk[mo]:
            for (ai,bi,q,(z,w)) in W.blk[mi]:
                ia,ba=W.iA[(ao,ai)]; ib,bb=W.iB[(bo,bi)]; f=np.where(L[ia].reshape(-1,L.shape[1]).max(0)>0)[0] if x*z<4000 else np.arange(L.shape[1])
                if len(f)==0: continue
                la=L[ia.ravel()][:,f]; la[ba.ravel()]=0; rb=R[f][:,ib.ravel()]; rb[:,bb.ravel()]=0; s.t.append((p,q,x,y,z,w,la.T.reshape(len(f),x,z),rb.reshape(len(f),y,w)))
    def dot(s,v):
        o=np.zeros(s.W.dim[s.mo])
        for p,q,x,y,z,w,la,rb in s.t: o[p:p+x*y]+=np.matmul(np.matmul(la,v[q:q+z*w].reshape(z,w)),rb.transpose(0,2,1)).sum(0).ravel()
        return o
    def diag(s):
        o=np.zeros(s.W.dim[s.mo])
        for p,q,x,y,z,w,la,rb in s.t:
            if p==q: o[p:p+x*y]+=np.einsum('fx,fy->xy',np.einsum('fxx->fx',la),np.einsum('fyy->fy',rb)).ravel()
        return o
    def Tdot(s,v):
        o=np.zeros(s.W.dim[s.mi])
        for p,q,x,y,z,w,la,rb in s.t: o[q:q+z*w]+=np.matmul(np.matmul(la.transpose(0,2,1),v[p:p+x*y].reshape(x,y)),rb).sum(0).ravel()
        return o
def zblock(W,c,m):                      # dense sector m of the matrix product operator Z in the order of Words
    B=c['B']; n=len(B); nA=W.net.nA
    def chain(rng,S,dig,left):
        cur={(0,()):None}
        # tensors M[out string, in string] as dict charge -> array (3^k,3^k,chi)
        T={0:np.ones((1,1,1))} if left else None
        if left:
            for k in rng:
                N={}
                for (ql,loc),x in B[k].items():
                    if ql not in T: continue
                    i,j=divmod(loc,3); qr=ql+int(m2[i]-m2[j]); a=T[ql]@x; s_=a.shape
                    if qr not in N: N[qr]=np.zeros((s_[0],3,s_[1],3,s_[2]))
                    N[qr][:,i,:,j]+=a
                T={q:v.reshape(v.shape[0]*3,v.shape[2]*3,-1) for q,v in N.items()}
        else:
            T={0:np.ones((1,1,1))}
            for k in reversed(rng):
                N={}
                for (ql,loc),x in B[k].items():
                    i,j=divmod(loc,3); qr=ql+int(m2[i]-m2[j])
                    if qr not in T: continue
                    a=np.tensordot(x,T[qr],axes=(1,0)) if False else np.einsum('ab,boi->aoi',x,T[qr]) if T[qr].ndim==3 else None
                    if ql not in N: N[ql]=np.zeros((x.shape[0],3,a.shape[1],3,a.shape[2]))
                    N[ql][:,i,:,j]+=a
                T={q:v.reshape(v.shape[0],v.shape[1]*v.shape[2],-1) for q,v in N.items()}
        return T
    if 'TL' not in c: c['TL']=chain(range(nA),None,None,True); c['TR']=chain(range(nA,n),None,None,False)
    TL,TR=c['TL'],c['TR']; out=np.zeros((W.dim[m],)*2)
    for (ao,bo,p,(x,y)) in W.blk[m]:
        for (ai,bi,q,(z,w)) in W.blk[m]:
            if ao-ai not in TL or ao-ai not in TR: continue
            la=TL[ao-ai][np.ix_(W.SA[ao],W.SA[ai])].reshape(x*z,-1); rb=TR[ao-ai][:,W.SB[bo]][:,:,W.SB[bi]].reshape(la.shape[1],-1); out[p:p+x*y,q:q+z*w]=(la@rb).reshape(x,z,y,w).transpose(0,2,1,3).reshape(x*y,z*w)
    return (out+out.T)/2
def smallest_t(c,nl,tol=1e-7):          # smallest t for which the small matrix is positive (floating point, only printed)
    lo,hi=c['t']-.02,c['t']
    while hi-lo>tol:
        m=(lo+hi)/2
        if small(dict(c,t=m),nl)[1]>0: hi=m
        else: lo=m
    return hi
def small(c,nl):                        # condition (2): [[M,C'],[C'^T,S M S]] > 0 with rounding bound
    nu1=np.array([1,RHO,0,0,0,0]); nu=np.ones(1)
    for _ in range(nl): nu=np.kron(nu,nu1)
    sgn,t=c['sgn'],c['t']; mu,v,l=c['mu'],c['v'],c['l']; S=mirror(nl); T=np.outer(nu1,nu1); C=(t+sgn)*T-sgn*2*RHO*PI
    for _ in range(nl-1): C=np.kron(C,PI)
    M=(v*mu)@v.T; Mb=(abs(v)*mu)@abs(v).T; Cp=C-np.outer(l,nu)-np.outer(nu,S*l); Cb=abs(C)+(2+2*abs(t))*np.outer(abs(nu),abs(nu))+np.outer(abs(l),nu)+np.outer(nu,abs(l))
    Big=np.block([[M,Cp],[Cp.T,np.outer(S,S)*M]]); Eb=gam(500)*np.block([[Mb,Cb],[Cb.T,Mb]]); d=Eb.sum(1)+gam(2000)*abs(np.diag(Big)).max()*len(Big)
    try: np.linalg.cholesky(Big-np.diag(d)); ok=True
    except np.linalg.LinAlgError: ok=False
    return ok,(np.linalg.eigvalsh(Big)[0]-d.max()),nu,M,Mb
def flipwords(nl):                      # rotation by pi on the words: k -> P[k] with sign sP[k]
    P=np.zeros(1,int); sP=np.ones(1)
    for _ in range(nl): P=(P[:,None]*6+np.array([0,1,3,2,5,4])[None]).ravel(); sP=np.kron(sP,np.array([1,1,1,-1,1,-1.]))
    return P,sP
def factor0(z,f,sg):                    # sector 0: factor R with F R = R on the even and F R = -R on the odd columns, exactly (rows are copies)
    n=len(f); i=np.arange(n); rep=i[i<=f]; fix=rep[f[rep]==rep]; two=rep[f[rep]!=rep]; assert (sg[fix]==1).all() and (sg[two]==sg[f[two]]).all(); out=[]
    for par in (1,-1):
        r_=np.concatenate([fix,two]) if par==1 else two; nf=len(fix) if par==1 else 0
        if len(r_)==0: continue
        g=(z[np.ix_(r_,r_)]+par*z[np.ix_(r_,f[r_])]*sg[r_][None])/2   # Z = sum over both parities of (rows with copies) g (columns with copies)
        if nf: g[:nf,:nf]=z[np.ix_(fix,fix)]; g[:nf,nf:]=z[np.ix_(fix,two)]; g[nf:,:nf]=g[:nf,nf:].T
        g=(g+g.T)/2; L=np.linalg.cholesky(g); R=np.zeros((n,len(r_))); R[r_]=L; R[f[two]]=par*sg[two][:,None]*L[nf:]; out.append(R)
    return np.concatenate(out,1)
BK=256
def check(W,c,Zof,pool,log=print,order=None,stop=None,delta=1e-7):
    """W: Words; c: sgn,t,mu,v,l,q; Zof(m): dense positive matrix of sector m >= 0 (floats).  Every sector prints its own line.
    G = L Z N + N Z L - sum mu V Z V^T.  Errors of the word matrices and of the products with R enter in second order only:
    X = VR + E:  (VR)(VR)^T <= (1+delta) X X^T + (1+1/delta) E E^T;   a = LR + Ea, b = NR + Eb:  LZN + NZL >= a b^T + b a^T
    - delta (a a^T + b b^T) - (1+1/delta)(Ea Ea^T + Eb Eb^T).   |E| <= g |V| |R| entrywise, products in blocks of BK columns."""
    import hashlib
    T0=time.time(); n,nl=W.net.n,W.net.nl; mu,v,l,Q=c['mu'],c['v'],c['l'],np.array(c['q']); q1=np.array([0,0,-1,1,1,-1]); qk=np.zeros(1,int); h1=np.array([0,0,1,1,1,1]); hp=np.zeros(1,int); assert (mu>=0).all()
    for _ in range(nl): qk=(qk[:,None]+q1[None]).ravel(); hp=(hp[:,None]+h1[None]).ravel()
    for i,q0 in enumerate(Q):           # M joins only words of one charge and one parity; l only words of charge 0 and even parity
        I=np.where(v[:,i]!=0)[0]; assert (qk[I]==q0).all() and len(set(hp[I]%2))<=1
    assert (l[(qk!=0)|(hp%2==1)]==0).all()
    P,sP=flipwords(nl); vf=np.empty_like(v); vf[P]=sP[:,None]*v; lf=np.empty_like(l); lf[P]=sP*l; assert (lf==l).all(); free=set(range(len(mu)))
    for i in range(len(mu)):            # M is exactly invariant under the rotation by pi: the set of (mu, +-v) is mapped to itself
        j=next((j for j in free if mu[j]==mu[i] and Q[j]==-Q[i] and ((v[:,j]==vf[:,i]).all() or (v[:,j]==-vf[:,i]).all())),None); assert j is not None,'M not invariant'; free.discard(j)
    from exactsym import selfadjoint; selfadjoint(c,nl); log('  the set of (mu, +-v) and l are exactly invariant under the exchange of the layers: Z -> sum mu V Z V^T is self-adjoint')
    ok2,e2_,nu,M,Mb=small(c,nl); log('  sign %+d t %.6f small matrix positive: %s (smallest eigenvalue minus rounding %.2e; positive down to t = %.6f)'%(c['sgn'],c['t'],ok2,e2_,smallest_t(c,nl)),flush=True)
    if not ok2: return False
    Rz={}; sha=hashlib.sha256()
    for m in range(0,n+1):              # (1) Z := R R^T exactly, R = computed factor of the candidate; Z_(-m) = F Z_m F^T
        z=Zof(m); z=(z+z.T)/2
        try: Rz[m]=factor0(z,W.flip[0],W.sig[0]) if m==0 else np.linalg.cholesky(z)
        except np.linalg.LinAlgError: log('  candidate Z not positive in sector %d'%m); return False
        assert abs(np.diag(Rz[m])).min()>0 or m==0; sha.update(Rz[m].tobytes()); guard('cert')
    f=W.flip[0]; r_=W.sig[0][:,None]*Rz[0]; g=np.empty_like(r_); g[f]=r_; ev=(g==Rz[0]).all(0); od=(g==-Rz[0]).all(0); assert (ev|od).all(),'Z_0 not invariant'; del g,r_
    for x in (mu,v,l,np.array([c['t'],float(c['sgn'])])): sha.update(np.ascontiguousarray(x).tobytes())
    sha=sha.hexdigest()[:16]; log('  M, l, Z_0 exactly invariant under the rotation by pi; checksum of the candidate %s  %.0fs %.0fMB'%(sha,time.time()-T0,rss()),flush=True)
    def rows(m,lo,hi):                  # rows lo..hi of R_m (m < 0: permuted rows with signs)
        if m>=0: return Rz[m][lo:hi]
        return None
    def absZ(m,x):                      # |R||R^T| x
        R=Rz[abs(m)]
        if m<0: f=W.flip[-m]; x=x[f]
        t_=np.zeros(R.shape[1])
        for c0 in range(0,len(R),1024): t_+=abs(R[c0:c0+1024]).T@x[c0:c0+1024]
        y=np.concatenate([abs(R[c0:c0+1024])@t_ for c0 in range(0,len(R),1024)])
        if m<0: o=np.empty(len(y)); o[f]=y; return o
        return y
    def VR(V,m):                        # V R_m, inner products of length <= BK, then a sum over the blocks
        R=Rz[abs(m)]
        if m<0: V=V[:,W.flip[-m]]*W.sig[-m][None]
        X=np.zeros((V.shape[0],R.shape[1])); tri=m!=0
        for b in range(0,len(R),BK): hi=min(b+BK,len(R)) if tri else R.shape[1]; X[:,:hi]+=V[:,b:b+BK]@R[b:b+BK,:hi]
        return X
    def syr(out,al,X,Y=None):           # out += al X X^T  or  al (X Y^T + Y X^T), lower triangle, in blocks of BK columns
        Xf=np.asfortranarray(X.T); Yf=None if Y is None else np.asfortranarray(Y.T); g=np.zeros((len(X),)*2,order='F')
        for b in range(0,Xf.shape[0],BK):
            if Y is None: g=bl.dsyrk(al,Xf[b:b+BK],1.0,g,trans=1,lower=1,overwrite_c=1)
            else: g=bl.dsyr2k(al,Xf[b:b+BK],Yf[b:b+BK],1.0,g,trans=1,lower=1,overwrite_c=1)
        out+=g
    nbl=max(W.dim.values())//BK+2; gE=gam(4000+BK+nbl+20); gS=gam(2*BK+2*nbl+len(mu)+300)   # 4000: more than the operations of one entry of a word matrix (at most 31 maps with at most 40 terms each, RHO good to 2u, final sum over <= 216 labels)
    done=[]; allok=True
    for mo in (order or list(range(0,n+1))):
        nn=W.dim[mo]; w=1/np.sqrt(AbsWord(W,nu,mo,mo).diag())   # weights: |x^T E x| <= sum (E w)_i / w_i x_i^2, E >= 0 symmetric
        def one(t,out):
            kind,i=t; vecs=((l,nu) if kind=='L' else (v[:,i],)); mi=mo if kind=='L' else mo-int(Q[i]); XX=[]
            for vec in vecs:
                XX.append(VR(W.mat(vec,mo,mi),mi)); a=AbsWord(W,vec,mo,mi); out['e']+=(1.0 if kind=='L' else mu[i])*a.dot(absZ(mi,a.Tdot(w))); del a
            ab=lambda X,x: np.concatenate([abs(X[c0:c0+1024])@x for c0 in range(0,len(X),1024)]); at=lambda X,x: sum(abs(X[c0:c0+1024]).T@x[c0:c0+1024] for c0 in range(0,len(X),1024))
            if kind=='L':
                a,b=XX; syr(out['G'],1.0,a,b); syr(out['G'],-delta,a); syr(out['G'],-delta,b); ta,tb=at(a,w),at(b,w); out['s']+=ab(a,tb+delta*ta)+ab(b,ta+delta*tb)
            else: X=XX[0]; syr(out['G'],-mu[i]*(1+delta),X); out['s']+=mu[i]*(1+delta)*ab(X,at(X,w))
            guard('cert')
        tasks=[('L',0)]+[('V',i) for i in range(len(mu)) if abs(mo-int(Q[i]))<=n and mu[i]>0]
        o=pool.sum(one,tasks,{'G':(nn,nn),'e':(nn,),'s':(nn,)},np.float64); G=np.tril(o['G']); G=G+np.tril(G,-1).T; dg=np.diag(G).copy()
        d1=(1+1/delta)*gE**2*o['e']/w*1.01; d2=gS*o['s']/w*1.01; d=d1+d2+gam(3*nn+100)*nn*abs(dg)*1.01; del o
        ok=bool((d<dg).all())
        if ok:
            H=G*w[:,None]; H*=w[None]; H[np.arange(nn),np.arange(nn)]-=d*w*w*1.0001
            try: np.linalg.cholesky(H)
            except np.linalg.LinAlgError: ok=False
            del H
        e=float(sl.eigvalsh(G*w[:,None]*w[None],subset_by_index=[0,0])[0]) if nn<=int(os.environ.get('EIGMAX','9000')) else float('nan'); allok&=ok; done.append(mo)   # e is only printed
        log('SECTOR %s sign %+d 2Sz=+-%d dim %d positive: %s  smallest eigenvalue (N-scaled) %.3e  rounding: second order %.1e, sums %.1e  candidate %s  sectors done %d of %d  bound if all pass: %sE/T <= %.6f  %.0fs %.0fMB'%(W.net.kind,c['sgn'],mo,nn,ok,e,(d1*w*w).max(),(d2*w*w).max(),sha,len(done),n+1,'' if c['sgn']>0 else '-',c['t'],time.time()-T0,rss()),flush=True)
        del G
        if not ok and stop: break
    allok&=sorted(done)==list(range(0,n+1)); log('PART %s sign %+d %sE/T <= %.6f %s candidate %s'%(W.net.kind,c['sgn'],'' if c['sgn']>0 else '-',c['t'],'CERTIFIED in all sectors' if allok else 'NOT certified',sha),flush=True); return allok
