"""PROGRAM 1, spectrum: inequality (C1), for all v in V:
  a_l(v,Gv) + theta (v,psi)(phi,Gv) - delta (v,Gv) - kappa|v|^2 - eta|Gv|^2 >= 0,  G v = v + sum_{jk in B'} S_jk (v,z_j) z_k,  ( , ) = L2 product, | | = gradient norm,
a_l = form of the linearisation at the cut field W_l; and (C2): (v,Gv)>0. Uses the matrix elements, tables and tail form of prog1.py (error rule there)."""
from prog1 import *
def load_S(f):
    """the stored symmetric matrix S: upper triangle row by row (.npz), or the full matrix (.npy)"""
    if f.endswith('.npy'): return np.load(f).astype(float)
    t=np.load(f)['upper'];n=(math.isqrt(8*len(t)+1)-1)//2;S=np.zeros((n,n));S[np.triu_indices(n)]=t;return S+np.triu(S,1).T

def l2gram(ty,a,l,n):
    """L2 Gram matrix, indices a (one parity, step 2), closed formulas; each entry a sum of terms of one sign"""
    j=a+2.-ty;z=len(a);i=np.arange(z);k2=ksq(l,n);mu=1./mult(l,n);c=np.sqrt(j+.5)/(2*j+1);P=np.zeros((z,z));P[i,i]=c*c*(2/(2*j+3)+2/(2*j-1));o=-c[:-1]*c[1:]*2/(2*j[:-1]+3);P[i[:-1],i[1:]]=o;P[i[1:],i[:-1]]=o
    if ty: return mu*P
    c1=c/(2*j+3);c0=-c*(1/(2*j+3)+1/(2*j-1));cm=c/(2*j-1);h=lambda i:2/(2*i+1);F=np.zeros((z,z));F[i,i]=c1**2*h(j+2)+c0**2*h(j)+cm**2*h(j-2)
    o=c1[:-1]*c0[1:]*h(j[:-1]+2)+c0[:-1]*cm[1:]*h(j[:-1]);F[i[:-1],i[1:]]=o;F[i[1:],i[:-1]]=o
    if z>2: o=c1[:-2]*cm[2:]*h(j[:-2]+2);F[i[:-2],i[2:]]=o;F[i[2:],i[:-2]]=o
    return mu*(P/k2+F)
class L2Dual:
    """functional (f,.) for a stored field f, on all basis functions (two indices beyond the last one of f are enough: the Gram matrix has band 2)"""
    def __init__(S,C):
        S.d={}
        for (ty,l,n,p),(m,x) in C.items():
            a=alist(ty,l,n,int(m.max())+5,p);z=np.zeros(len(a));z[(m-a[0])//2]=x;g=l2gram(ty,a,l,n);S.d[(ty,l,n,p)]=(a,g@z,abs(g)@abs(z))
    def on(S,key,a,U,ab=False):
        r=S.d.get(key)
        if r is None: return np.zeros(len(U))
        v=np.zeros(max(int(r[0].max()),int(a.max()))+1);v[r[0]]=r[2 if ab else 1];v=v[a];return abs(U)@v if ab else U@v
    def dims(S): return max(k[1] for k in S.d),max(k[2] for k in S.d),max(int(v[0].max()) for v in S.d.values())
def modes(f,rows=(1,2)):
    Z=np.load(f);out=[split({tuple(map(int,k.split('_'))):(Z[k][0].astype(int),Z[k][r]) for k in Z.files if k!='mu'}) for r in rows];return out
def setup(cfg):
    Re,C=loadsol(cfg['sol']);lo,_=trunc(C,*cfg['cut']);O=Op(lo,Re,cfg['Lam'],cfg.get('pad',8));phi,psi=modes(cfg['eig']);A,B=L2Dual(phi),L2Dual(psi);kt=cfg['kappa']+cfg['eta'];de=cfg['delta']
    s=list(cfg['s']);s[0]=s[0]+de/Re*(1+1e-12)+(1e-15 if de else 0);form=TailForm(Re,kt,s,cfg['smax']+de/Re+1e-12,O.J)
    for D in (A,B): d=D.dims();assert d[0]<=O.L2 and d[1]<=O.N2 and d[2]<O.J
    assert (1-kt)*min((al*(O.L2+1))**2,(ga*(O.N2+1))**2)*(1-1e-9)>Re*cfg['smax']+de
    # B' = first functions of each class: their L2 and V products with the tail vanish (band 2 in the list for ty 0, 1 for ty 1)
    N=[];low=[]
    for k,(a,U) in O.U.items():
        i=len(U);q=max(0,i-(2 if k[0]==0 else 1))
        for r in range(q): assert not U[r,r+1:].any()      # z_r in B' uses only the indices up to its own: exact
        g=l2gram(k[0],a,k[1],k[2]);N.append((O.ix[k],U@g@U.T,abs(U)@abs(g)@abs(U).T,q));low+=list(range(O.ix[k].start,O.ix[k].start+q))
    return Re,O,A,B,form,N,np.array(low)
def tails2(O,A,B,form,cfg,ab,ai,bi,aa=None,ba=None):
    """yields C_L, C_D of the complete form in the coordinates of the tail form"""
    th,kap,eta,de=cfg['theta'],cfg['kappa'],cfg['eta'],cfg['delta']
    for kk,a,U,e,r,ra in O.tails(form,ab):
        l,n=kk[1:3];CL,CD=r
        if kk in O.U:
            aa_,UU=O.U[kk];i0=len(UU);full=np.r_[O.In[kk],a];assert (full[:len(aa_)]==aa_).all();g=UU@bandgram(kk[0],full,l,n)[:len(aa_),i0:]@U.T;h=UU@l2gram(kk[0],full,l,n)[:len(aa_),i0:]@U.T;s=O.ix[kk];CL[s]+=(1-2*eta)*g-de*h;CD[s]+=(1-kap-eta)*g-de*h
        at,bt=A.on(kk,a,U),B.on(kk,a,U);CL+=th*np.outer(ai,bt);CD+=th/2*(np.outer(bi,at)+np.outer(ai,bt));x=None
        if ab:
            La,Da=ra
            if kk in O.U:
                ga_=abs(UU)@abs(bandgram(kk[0],full,l,n)[:len(aa_),i0:])@abs(U).T+de*abs(UU)@abs(l2gram(kk[0],full,l,n)[:len(aa_),i0:])@abs(U).T;La[s]+=ga_;Da[s]+=ga_
            aA,bA=A.on(kk,a,U,True),B.on(kk,a,U,True);La+=abs(th)*np.outer(aa,bA);Da+=abs(th)/2*(np.outer(ba,aA)+np.outer(aa,bA));x=(La,Da,at,bt,aA,bA)
        yield kk,CL,CD,e,x
def tails_raw(S,form,ab):      # as Op.tails without any unit part
    for l in range(S.L2+1):
        for n in range(S.N2+1):
            for ty,par in KEYS:
                kk=(ty,l,n,par);full=alist(ty,l,n,S.J,par);a=full[len(S.In.get(kk,())):]
                if not len(a): continue
                U,e=form(ty,a,l,n);r=S.col(kk,a,U,False)
                if r is None: S.nocoup.add(kk);continue      # Q_T>0 was checked by form; phi, psi must vanish there (checked at the end)
                yield kk,a,U,e,r,(S.col(kk,a,U,True) if ab else None)
Op.tails=tails_raw;Op.nocoup=set()
def matrices(cfg,tag):
    """floating point: D,L of the block and DD,LD,LL of the tail, saved"""
    Re,O,A,B,form,N,low=setup(cfg);n=O.n;I=np.arange(n);th,de=cfg['theta'],cfg['delta'];pr('  block %d (B\' %d), tail l<=%d n<=%d j<=%d, Q %d, W %s %.0fs mem %.0f'%(n,len(low),O.L2,O.N2,O.J,O.Q,(O.Lw,O.Nw,O.Jw),time.time()-T0,mem()))
    L,D,_,_=O.inblock();D=.5*(D+D.T);ai=np.zeros(n);bi=np.zeros(n);L[I,I]+=1
    for k,(a,U) in O.U.items(): ai[O.ix[k]]=A.on(k,a,U);bi[O.ix[k]]=B.on(k,a,U)
    for i in range(n): L[i]+=th*ai[i]*bi;D[i]+=th/2*(ai[i]*bi+bi[i]*ai)
    for s,g,_,_ in N: L[s,s]-=de*g;D[s,s]-=de*g
    np.save(tag+'_L.npy',L);np.save(tag+'_D.npy',D);del L,D;pr('  in-block %.0fs mem %.0f'%(time.time()-T0,mem()))
    X=[np.zeros((n,n),order='F') for _ in range(3)];cnt=0;buf=[[],[]];w=0
    def fl():
        P,Q=[np.asfortranarray(np.hstack(b)) for b in buf];buf[0].clear();buf[1].clear();X[0]=dgemm(1.,Q,Q,1.,X[0],trans_b=1,overwrite_c=1);X[1]=dgemm(1.,P,Q,1.,X[1],trans_b=1,overwrite_c=1);X[2]=dgemm(1.,P,P,1.,X[2],trans_b=1,overwrite_c=1)
    for kk,CL,CD,e,_ in tails2(O,A,B,form,cfg,False,ai,bi):
        buf[0].append(CL);buf[1].append(CD);w+=CL.shape[1];cnt+=CL.shape[1]
        if w>=300: fl();w=0;mem()
    fl()
    for nm,x in zip(('DD','LD','LL'),X): np.save(tag+'_%s.npy'%nm,x)
    np.savez(tag+'_N.npz',low=low,ix=np.array([(s.start,s.stop,q) for s,_,_,q in N]),**{'g%d'%i:g for i,(s,g,_,q) in enumerate(N)});pr('RESULT matrices %s: n %d low %d tail functions %d %.0fs mem %.0f'%(tag,n,len(low),cnt,time.time()-T0,mem()))
if __name__=='__main__' and sys.argv[1]=='mat': matrices(json.load(open(sys.argv[2])),sys.argv[3])
def sym(K):
    n=len(K)
    for i in range(0,n,200): x=.5*(K[i:i+200,i:]+K[i:,i:i+200].T);K[i:i+200,i:]=x;K[i:,i:i+200]=x.T
def verify_cone(cfg):
    """(C1) and (C2) with rounding bounds, for the stored symmetric S"""
    Re,O,A,B,form,N,low=setup(cfg);n=O.n;th,kap,eta,de=cfg['theta'],cfg['kappa'],cfg['eta'],cfg['delta'];S=load_S(cfg['S']);q0=len(low);assert S.shape==(q0,q0) and (S==S.T).all() and np.isfinite(S).all();S*=float(cfg.get('sign',1.));I=np.arange(n)
    pos=np.full(n,-1);pos[low]=np.arange(q0);Y=np.zeros((q0,n));dY=0.;nN=0.;Sa=abs(S);gD=gam(DEPTH+n+10)
    for s,g,ga_,q in N:
        nN+=(ga_**2).sum()
        if q: c=slice(pos[s.start],pos[s.start]+q);Y[:,s]=.5*(S[:,c]@g[:q]);dY+=((Sa[:,c]@ga_[:q])**2).sum()
    # (C2): X(N11+N11 S N11)X^T >= shift > 0, X = inverse Cholesky factors of the blocks of N11
    P=S.copy();E=Sa.copy();cl=[(slice(pos[s.start],pos[s.start]+q),g[:q,:q],ga_[:q,:q]) for s,g,ga_,q in N if q];inv=[]
    for c,g,ga_ in cl: x=np.linalg.inv(np.linalg.cholesky(g));inv.append(np.tril(x));P[c]=(np.tril(x)@g)@P[c];E[c]=(abs(np.tril(x))@ga_)@E[c]
    for (c,g,ga_),x in zip(cl,inv): P[:,c]=P[:,c]@(g@x.T);E[:,c]=E[:,c]@(ga_@abs(x).T);P[c,c]+=x@g@x.T;E[c,c]+=abs(x)@ga_@abs(x).T
    P=.5*(P+P.T);e2=gD*np.linalg.norm(E)*UP*1.01;sh=e2+2*gam(q0+2)*abs(np.diag(P)).sum()*1.01;low_ev=sl.eigh(P,eigvals_only=True,subset_by_index=[0,1]);P[np.arange(q0),np.arange(q0)]-=sh
    try: sl.cholesky(P,overwrite_a=True);ok2=True
    except sl.LinAlgError: ok2=False
    pr('RESULT C2 %s: G positive; smallest eigenvalues (L2, floating point) %.4g %.4g, shift %.1e  %.0fs mem %.0f'%('OK' if ok2 else 'FAIL',*low_ev,sh,time.time()-T0,mem()));del P,E,Sa,S
    dY=gD*.5*math.sqrt(dY)*UP;nN=math.sqrt(nN)*UP;nY=np.linalg.norm(Y)*UP;L,D,la,da=O.inblock();asy=max(abs(D[i:i+256]-D[:,i:i+256].T).max() for i in range(0,n,256));pr('  block %d (B\' %d) %.0fs mem %.0f'%(n,q0,time.time()-T0,mem()))
    ai,bi,aa,ba=[np.zeros(n) for _ in range(4)]
    for k,(a,U) in O.U.items(): s=O.ix[k];ai[s]=A.on(k,a,U);bi[s]=B.on(k,a,U);aa[s]=A.on(k,a,U,True);ba[s]=B.on(k,a,U,True)
    L[I,I]+=1-2*eta;K=D;del D;K[I,I]+=1-kap-eta
    for i in range(n): L[i]+=th*ai[i]*bi;K[i]+=th/2*(ai[i]*bi+bi[i]*ai)
    for s,g,_,_ in N: L[s,s]-=de*g;K[s,s]-=de*g
    nab=np.linalg.norm(aa)*np.linalg.norm(ba)*abs(th)*UP;x0=nab+de*nN+2*math.sqrt(n);nL=np.linalg.norm(L)*UP
    err=(2*nY+1)*(O.eG*math.sqrt(n)+gD*(la+x0))+gD*(da+x0)+asy*n+4*eta*nY**2*O.eG+2*dY*(nL+4*eta*nY)+4*eta*dY**2
    L=L[low];K+=2*(Y.T@L);del L
    for i in range(0,n,256): K[i:i+256]-=4*eta*(Y[:,i:i+256].T@Y)      # K is symmetrised below: only x^T K x matters
    sym(K);err+=gam(n+10)*(2*nY*(nL+1)+4*eta*nY**2)*UP+gam(20)*np.linalg.norm(K)
    S_=np.zeros((n,n),order='F');sm=sM=0.;ta=tb=0.;emax=0.;cnt=0;buf=[];w=0;nb=0
    def fl(): 
        nonlocal S_;M=np.asfortranarray(np.hstack(buf));buf.clear();S_=dgemm(1.,M,M,1.,S_,trans_b=1,overwrite_c=1)
    for kk,CL,CD,e,(La,Da,at,bt,aA,bA) in tails2(O,A,B,form,cfg,True,ai,bi,aa,ba):
        M=CD+Y.T@CL[low];nl=np.linalg.norm(La);nd=np.linalg.norm(Da);sm+=(gD*UP*(nd+nY*nl)+dY*nl)**2;sM+=(M*M).sum();buf.append(M);w+=M.shape[1];cnt+=M.shape[1]
        ta+=(np.linalg.norm(at)+gam(DEPTH)*np.linalg.norm(aA))**2;tb+=(np.linalg.norm(bt)+gam(DEPTH)*np.linalg.norm(bA))**2;emax=max(emax,e)
        if w>=300: fl();w=0;nb+=1;mem()
    if buf: fl()
    assert not any(k in A.d or k in B.d for k in O.nocoup)
    lost=emax+abs(th)*math.sqrt(ta*tb)*UP*(1+2*emax);fac=1/(1-lost)*(1+1e-12);eS=fac*(2*math.sqrt(sM*sm)+sm+gam(1000+nb+300)*sM)*UP;S_*=fac;K-=S_;err+=eS+gam(20)*(np.linalg.norm(K)+np.linalg.norm(S_));del S_
    pr('  tail functions %d %.0fs mem %.0f: |phi_T| %.2e |psi_T| %.2e eps_max %.1e factor %.6f tr %.3g error of the tail sum %.2e total error %.2e (|Y| %.3g, eps_G %.1e)'%(cnt,time.time()-T0,mem(),ta**.5,tb**.5,emax,fac,sM,eS,err,nY,O.eG))
    sym(K);lm=sl.eigh(K,eigvals_only=True,subset_by_index=[0,2]) if cfg.get('eigs',1) else (0,0,0);tr=abs(np.diag(K)).sum();sh=err+2*gam(n+2)*tr*1.01+4*u*np.linalg.norm(K);K[I,I]-=sh
    try: sl.cholesky(K,overwrite_a=True,check_finite=True);ok=True
    except sl.LinAlgError: ok=False
    pr('RESULT C1 %s: kappa %.5g eta %.5g delta %.3g theta %.8g, block %d, tail functions %d; smallest eigenvalues (floating point) %.3e %.3e %.3e, shift %.2e, %.0fs mem %.0f'%('OK' if ok else 'FAIL',kap,eta,de,th,n,cnt,*lm,sh,time.time()-T0,mem()));return ok and ok2
if __name__=='__main__' and sys.argv[1]=='op': verify_cone(json.load(open(sys.argv[2])))
