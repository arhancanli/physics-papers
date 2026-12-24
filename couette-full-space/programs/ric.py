"""Not rigorous: finds the symmetric matrix S (functions B') by a Riccati equation; also the test over frequencies. Arguments: tag kappa eta e [out] ; e = slack kept in the block. env KYP='(0.,10.)' frequencies."""
import numpy as np,scipy.linalg as sl,sys,time,resource,os
tag,kap,eta,e=sys.argv[1],*[float(t) for t in sys.argv[2:5]];out=sys.argv[5] if len(sys.argv)>5 else None;T0=time.time();LIM=float(os.environ.get('LIM','700'))
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>LIM: print('RESULT STOP memory %.0f'%m,flush=True);os._exit(3)
    return m
say=lambda *a:print(*a,flush=True)
Z=np.load(tag+'_N.npz');low=Z['low'];ix=Z['ix'];Ns=[Z['g%d'%i] for i in range(len(ix))];n=int(ix[-1][1]);hi=np.setdiff1d(np.arange(n),low);f=1+1e-8
K0=np.load(tag+'_D.npy');K0-=f*np.load(tag+'_DD.npy');K0=.5*(K0+K0.T);I=np.arange(n);K0[I,I]+=1-kap-eta-e
A0=np.load(tag+'_L.npy');A0-=f*np.load(tag+'_LD.npy');A0[I,I]-=2*eta;A0=A0[low]
DE=float(os.environ.get('DEL','0'))      # extra shift, block part only (kill test)
if DE:
    LN=np.zeros((n,n))
    for (s,t,q),g in zip(ix,Ns): LN[s:t,s:t]=DE*g
    K0-=LN;A0-=LN[low];del LN
# coordinates a = E n~ + F b, class by class; n~ L2-orthonormal: a_low = C^{-T} n~ - N11^{-1}N12 b
pos=np.full(n,-1);pos[low]=np.arange(len(low));ph=np.full(n,-1);ph[hi]=np.arange(len(hi));cl=[]
for (s,t,q),g in zip(ix,Ns):
    if q: c=np.linalg.cholesky(g[:q,:q]);cl.append((slice(pos[s],pos[s]+q),np.linalg.inv(c),c,-np.linalg.solve(g[:q,:q],g[:q,q:]),ph[s+q:t]))
def EF(X):          # X (.., n) -> (X E, X F)
    P=X[:,low];Q=X[:,hi]
    for s,ci,c,x,h in cl:
        if len(h): Q[:,h]+=P[:,s]@x
        P[:,s]=P[:,s]@ci.T
    return P,Q
def tl(X):          # C^{-1} X
    for s,ci,c,x,h in cl: X[s]=ci@X[s]
    return X
P,Q=EF(K0);del K0;P1,P2=EF(P.T.copy());del P;Knn=P1.T;Knb=P2.T.T;del P1      # Knn = E^T K0 E ; P2 = (F^T K0 E)^T
Kbn=P2.T;_,Kbb=EF(Q.T.copy());del Q;Kbb=.5*(Kbb+Kbb.T);AE,AF=EF(A0);del A0;AE=tl(AE);AF=tl(AF);lb=np.linalg.eigvalsh(Kbb)[0]
W=np.linalg.solve(Kbb,np.hstack([Kbn,AF.T]));m=len(low);H=Knn-Kbn.T@W[:,:m];H=.5*(H+H.T);A=AE-AF@W[:,:m];LL=np.load(tag+'_LL.npy')[np.ix_(low,low)];LL*=f;j=np.arange(m);LL[j,j]+=4*eta;LL=tl(tl(LL).T);LL+=AF@W[:,m:];LL=.5*(LL+LL.T);del Knn,AE,AF,W
say('  n %d low %d  smallest eigenvalue of the eliminated part %.3f, kappa %g eta %g slack %g  %.0fs mem %.0f'%(n,m,lb,kap,eta,e,time.time()-T0,mem()))
V=np.zeros((m,m))      # V-Gram in the coordinates n~ (b = 0) for normalised eigenvalues
for s,ci,c,x,h in cl: V[s,s]=ci@ci.T
if os.environ.get('KYP'):
    R=sl.cholesky(LL);Z0=sl.solve_triangular(R,A,trans='T',overwrite_b=False);Z1=sl.solve_triangular(R,np.eye(m),trans='T');S0=H+Z0.T@Z0;S2=Z1.T@Z1;A1=Z0.T@Z1;A1-=A1.T.copy();del Z0,Z1,R
    def vs(X):      # V-orthonormal coordinates
        for q_,c_ in vc: X[q_]=c_@X[q_]
        for q_,c_ in vc: X[:,q_]=X[:,q_]@c_.T
        return X
    vc=[(s_,np.linalg.inv(np.linalg.cholesky(V[s_,s_]))) for s_,*_ in cl];S0,S2,A1=vs(S0),vs(S2),vs(A1)
    for w in eval(os.environ['KYP']):
        H_=np.empty((m,m),complex,order='F');H_.real=S0;H_.real+=w*w*S2;H_.imag=A1;H_.imag*=w;ev=sl.eigh(H_,subset_by_index=[0,2],eigvals_only=True,overwrite_a=True,check_finite=False);del H_;say('  w %5.1f: %.4f %.4f %.4f  %.0fs'%(w,*ev,time.time()-T0));mem()
    del S0,S2,A1
if out:
    # with X=-S~: -A^T X - X A - X (LL/2) X + 2H = 0, structure-preserving doubling
    gam=60.;H*=2;Zm=-A;Zm[j,j]-=gam;Ai=np.linalg.inv(Zm);Wm=Zm.T.copy();X=Ai@LL;X*=.5;Wm+=H@X;Wi=np.linalg.inv(Wm);del Wm,Zm;E=2*gam*Wi.T;E[j,j]+=1;G=2*gam*(X@Wi);X=Wi@H;del Wi;Hk=2*gam*(X@Ai);del Ai,X
    for k in range(24):
        Zm=G@Hk;Zm[j,j]+=1;Zm=np.linalg.inv(Zm);Wm=Zm@E;X1=E.T@(Hk@Wm);X=E@Zm;del Zm;G+=(X@G)@E.T;E=X@E;del X,Wm;Hk+=X1;G=.5*(G+G.T);Hk=.5*(Hk+Hk.T);d=np.linalg.norm(X1)/np.linalg.norm(Hk);del X1;mem()
        if d<1e-10 or not np.isfinite(d): break
    del E,G;S=-Hk;K=H/2+.5*(S@A);X=.5*(S@A);K=H/2+X+X.T;X=S@LL;K-=.25*(X@S);del X;k0=sl.eigh(.5*(K+K.T),V,eigvals_only=True,subset_by_index=[0,2],overwrite_a=True);del K
    e_=sl.eigh(S+np.eye(m),eigvals_only=True);say('  doubling %d steps, last %.0e; form in the block above the slack: %.2e %.2e %.2e; eigenvalues of G (L2): %.4g %.4g .. %.4g'%(k+1,d,*k0,e_[0],e_[1],e_[-1]))
    # back to the functions z_j: S~ = C^T S C
    S=S.copy()
    for s,ci,c,x,h in cl: S[s]=ci.T@S[s]
    for s,ci,c,x,h in cl: S[:,s]=S[:,s]@ci
    S=.5*(S+S.T);np.save(out,S);say('RESULT riccati saved, |S| %.3g  %.0fs mem %.0f'%(np.linalg.norm(S),time.time()-T0,mem()))
else: say('RESULT kyp done %.0fs mem %.0f'%(time.time()-T0,mem()))
