"""PROGRAM 2, operator part (no import from program 1). With the matrix P of G: G z_i = sum_k P_ki z_k, P = 1 + S N.
C1: sym(P^T A) - kappa - eta P^T P - f M M^T > 0, A_ij = a_l(z_j,z_i)+sum_q theta_q (z_j,psi_q)(phi_q,z_i)-delta(z_j,z_i), M = (P^T C_L + C_R)/2 - (kappa+eta P^T) g, C_R = adjoint coupling."""
from p2a import *
ONE=lambda Yt:np.ones(len(Yt.y))
l2=lambda kind,js,l,n,Yt,ab=False:gramq(kind,js,l,n,Yt,ab,ONE(Yt))
class Func:        # (f,.)_{L2} for a stored field f: on index lists js, with the L2 Gram matrix by quadrature
    def __init__(S,F,Yt): S.p=pick(F);S.Y=Yt
    def __call__(S,key,js,W,ab=False):
        if key not in S.p: return np.zeros(len(W))
        j0,x=S.p[key];lo=int(j0[0]);hi=int(max(j0[-1],js[-1]));al=np.arange(int(js[0]) if js[0]<lo else lo,hi+1,2);G=l2(key[0],al,key[1],key[2],S.Y,ab);z=np.zeros(len(al));z[(j0-al[0])//2]=x;s=(js-al[0])//2
        return abs(W)@(G[s]@abs(z)) if ab else W@(G[s]@z)
def cone(cfg):
    ka,et,de,th=[cfg[k] for k in ('kappa','eta','delta','theta')];c_=CLS[cfg['cls']];nq=len(th);Re,F=read(cfg['sol']);lo,_=cutfield(F,*cfg['cut']);B=Form(lo,Re,cfg['Lam'],int(cfg['pad']),c_);n=B.n;I=np.arange(n);fp=read(cfg['eig'],range(2*nq),c_) if nq else [];sc=list(cfg['s']);sc[0]+=de/Re+(1e-15 if de else 0);tb=TailB(Re,ka+et,sc,cfg['smax']+de/Re+1e-12,B.jt)
    dd=[f.dims() for f in fp]+[(0,0,0)];assert max(d[0] for d in dd)<=B.l2 and max(d[1] for d in dd)<=B.n2 and max(d[2] for d in dd)+4<=B.jt and (1-ka-et)*min((AX*(B.l2+1))**2,(AZ*(B.n2+1))**2)*(1-1e-9)>Re*cfg['smax']+de
    a_=[Func(f,B.Y) for f in fp[0::2]];b_=[Func(f,B.Y) for f in fp[1::2]];S=np.load(cfg['S']).astype(float)*float(cfg.get('sign',1.));assert (S==S.T).all()
    # order of the stored S: l, n, kind P before T, for T odd j... : parity of j 0,1 for P and 1,0 for T; per class all functions but the last two (P) or the last one (T)
    order=[];c0=0;cls={}
    for l in range(B.lm+1):
        for m in range(B.nm+1):
            for kind,es in (('P',(0,1)),('T',(1,0))):
                for e in es:
                    k=(kind,l,m,e)
                    if k in B.C: q=max(0,len(B.C[k][1])-(2 if kind=='P' else 1));cls[k]=(c0,q);c0+=q
    assert c0==len(S);Nb={}
    for k,(js,C) in B.C.items():
        q=cls[k][1]
        for r in range(q): assert not C[r,r+1:].any()
        Nb[k]=(C@l2(k[0],js,k[1],k[2],B.Y)@C.T,abs(C)@l2(k[0],js,k[1],k[2],B.Y,True)@abs(C).T)
    idx=np.concatenate([np.arange(B.ix[k].start,B.ix[k].start+cls[k][1]) for k in cls]).astype(int);P2=np.zeros((c0,n));eP=0.;Nn=0.
    for k in cls:
        (c,q),(N,Na)=cls[k],Nb[k];Nn+=(Na**2).sum()
        if q: P2[:,B.ix[k]]=S[:,c:c+q]@N[:q];eP+=((abs(S[:,c:c+q])@Na[:q])**2).sum()
    eP=GA*ST*math.sqrt(eP);Nn=math.sqrt(Nn)*ST      # P = 1 + P2 (rows idx)
    # C2 : N + N S N > 0 on the functions B', scaled to unit L2 length by the diagonal of N
    dg=np.concatenate([np.diag(Nb[k][0])[:cls[k][1]] for k in cls]);w=1/np.sqrt(dg);T=np.zeros((c0,c0));Ta=np.zeros((c0,c0))
    for k in cls: c,q=cls[k];T[c:c+q]=Nb[k][0][:q,:q]@S[c:c+q];Ta[c:c+q]=Nb[k][1][:q,:q]@abs(S[c:c+q])
    for k in cls: c,q=cls[k];N,Na=[t[:q,:q] for t in Nb[k]];T[:,c:c+q]=T[:,c:c+q]@N;Ta[:,c:c+q]=Ta[:,c:c+q]@Na;T[c:c+q,c:c+q]+=N;Ta[c:c+q,c:c+q]+=Na
    T*=w[:,None];T*=w;Ta*=w[:,None];Ta*=w;T=.5*(T+T.T);sh=GA*ST*np.linalg.norm(Ta)+2.1*g_(c0+2)*abs(np.diag(T)).sum();ev=sl.eigh(T,eigvals_only=True,subset_by_index=[0,1]);T[np.arange(c0),np.arange(c0)]-=sh
    try: sl.cholesky(T,overwrite_a=True,lower=True);ok2=True
    except sl.LinAlgError: ok2=False
    say('RESULT P2 C2 %s: G positive, smallest eigenvalues %.4g %.4g (diagonal scaling), shift %.1e, %.0fs mem %.0f'%('OK' if ok2 else 'FAIL',*ev,sh,time.time()-T0,mem()));del T,Ta
    A=np.zeros((n,n));an=0.
    for k,(js,C) in B.C.items(): A[:,B.ix[k]]=B.block(k,js,C,False)[0];an+=(B.block(k,js,C,True)[0]**2).sum()
    ai,bi,aa,ba=[np.zeros((nq,n)) for _ in range(4)]
    for k,(js,C) in B.C.items():
        s=B.ix[k];A[s,s]-=de*Nb[k][0]
        for q in range(nq): ai[q,s]=a_[q](k,js,C);bi[q,s]=b_[q](k,js,C);aa[q,s]=a_[q](k,js,C,True);ba[q,s]=b_[q](k,js,C,True)
    A[I,I]+=1
    for q in range(nq):
        for i in range(n): A[i]+=th[q]*ai[q,i]*bi[q]
    nab=sum(abs(th[q])*np.linalg.norm(aa[q])*np.linalg.norm(ba[q]) for q in range(nq))*ST*ST;an=ST*(math.sqrt(an)+de*Nn+nab+math.sqrt(n));nA=np.linalg.norm(A)*ST;nP=np.linalg.norm(P2)*ST+math.sqrt(n);nQ=np.linalg.norm(P2)*ST
    K=.5*A;K+=.5*(P2.T@A[idx]);del A;K+=K.T.copy();X=P2.T@P2;X[idx]+=P2;X[:,idx]+=P2.T;K-=et*X;del X;K[I,I]-=ka+et
    err=nP*(GA*an+B.eg*math.sqrt(n))+eP*nA+(ka*math.sqrt(n)+et*nP**2)*B.eg+et*2*eP*nP*1.01+g_(n+20)*(nP*nA+et*nP**2+np.linalg.norm(K))*2
    say('  P2 block %d (B\' %d), %d points in y, |P-1| %.3g, error of the block %.2e, %.0fs mem %.0f'%(n,c0,B.Y.M+1,nQ,err,time.time()-T0,mem()));Q=np.zeros((n,n));tr=es=0.;ta=[0.]*nq;tc=[0.]*nq;em=0.;cnt=0;buf=[];wd=0;nbuf=0
    def flush():
        X=np.hstack(buf);buf.clear()
        for i in range(0,n,160): Q[i:i+160]+=X[i:i+160]@X.T
    for l in range(B.l2+1):
        for m in range(B.n2+1):
            for kind in 'PT':
                for e in (0,1):
                    k=(kind,l,m,e);full=jl(kind,l,m,e,B.jt,c_);i0=len(B.B.get(k,()));js=full[i0:]
                    if not len(js): continue
                    W,ep=tb(kind,js,l,m);em=max(em,ep);CL,CD=B.block(k,js,W,False);aL,aD=B.block(k,js,W,True);CR=2*CD-CL;aR=2*aD+aL;g=None
                    if i0:
                        al,C=B.C[k];s=B.ix[k];g=C@gramq(kind,full,l,m,B.Y)[:len(al),i0:]@W.T;h=C@l2(kind,full,l,m,B.Y)[:len(al),i0:]@W.T;ga=abs(C)@(gramq(kind,full,l,m,B.Y,True)+de*l2(kind,full,l,m,B.Y,True))[:len(al),i0:]@abs(W).T;CL[s]+=g-de*h;CR[s]+=g-de*h;aL[s]+=2*ga;aR[s]+=2*ga
                    
                    for q in range(nq):
                        at,bt,xa,xb=a_[q](k,js,W),b_[q](k,js,W),a_[q](k,js,W,True),b_[q](k,js,W,True);CL+=th[q]*np.outer(ai[q],bt);CR+=th[q]*np.outer(bi[q],at);aL+=abs(th[q])*np.outer(aa[q],xb);aR+=abs(th[q])*np.outer(ba[q],xa)
                        ta[q]+=(np.linalg.norm(at)+GA*np.linalg.norm(xa))**2;tc[q]+=(np.linalg.norm(bt)+GA*np.linalg.norm(xb))**2
                    if g is not None: CL[s]-=2*et*g;CR[s]-=2*ka*g      # -(kappa+eta P^T)g inside (P^T C_L+C_R)/2
                    M=.5*(CL+CR);M+=.5*(P2.T@CL[idx]);nl=np.linalg.norm(aL)*ST;nr=np.linalg.norm(aR)*ST;d=GA*ST*(.5*nP*nl*1.02+.5*nr)+.5*eP*nl;es+=d*d;tr+=(M*M).sum();buf.append(M);wd+=M.shape[1];cnt+=M.shape[1]
                    if wd>=300: flush();wd=0;nbuf+=1;mem()
    if buf: flush()
    assert em+sum(abs(th[q])*math.sqrt(ta[q]*tc[q]) for q in range(nq))*1.01<.5,'rank-one terms too large on the tail'
    f=1/(1-em-sum(abs(th[q])*math.sqrt(ta[q]*tc[q]) for q in range(nq))*1.01)*(1+1e-12);Q*=f;K-=Q;eQ=f*(2*math.sqrt(tr*es)+es+g_(1200+nbuf)*tr)*ST;err+=eQ+g_(30)*(np.linalg.norm(K)+np.linalg.norm(Q));del Q
    say('  P2 tail functions %d, factor %.6f, eps %.1e, eps_G %.1e, tr %.3g, error of the tail %.2e, total %.2e, %.0fs mem %.0f'%(cnt,f,em,B.eg,tr,eQ,err,time.time()-T0,mem()));K+=K.T.copy();K*=.5;K=np.asfortranarray(K)
    lm=sl.eigh(K,eigvals_only=True,subset_by_index=[0,2],check_finite=False);sh=err+2.1*g_(n+2)*abs(np.diag(K)).sum()+8*U0*np.linalg.norm(K);K[I,I]-=sh
    try: sl.cholesky(K,overwrite_a=True,lower=True);ok=True
    except sl.LinAlgError: ok=False
    say('RESULT P2 C1 %s: class %s kappa %.5g eta %.5g delta %.3g theta %s block %d tail %d; smallest eigenvalues %.3e %.3e %.3e, shift %.2e, %.0fs mem %.0f'%('OK' if ok else 'FAIL',cfg['cls'],ka,et,de,th,n,cnt,*lm,sh,time.time()-T0,mem()));return ok and ok2
if __name__=='__main__': cone(json.load(open(sys.argv[1])))
