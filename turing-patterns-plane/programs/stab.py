#!/usr/bin/env python3
# Bloch stability of the hexagon solution enclosed by exist.py, for all Bloch vectors xi of the irreducible twelfth of the Brillouin zone with |xi| >= xi0.
# For each cell of xi: P = P_N + diag(1,1/sigma) (tail), P_N fixed for the cell; proved: Re<V,P L_xi V> <= -m |V|_H^2 (H>=1) and P>0.
# Floating point with a priori rounding bounds (gamma_n) and Rump's Cholesky criterion.  usage: stab.py OUT.npz XI0 [HI]: all xi with XI0 <= |xi| <= HI ; near xi=0: near0.py
import sys,time,resource,numpy as np
from scipy.linalg import solve_continuous_lyapunov,cholesky,LinAlgError,lu_factor,lu_solve
U=2.0**-53; CH=150; gam=lambda n: 1.05*(n+12)*U
s=17.; sig=301.; c=0.6; d=1.07; D=sig*d; R3=np.sqrt(3.)/2
fro=lambda X: float(np.sqrt((X*X).sum()))*(1+1e-10)
LAT=0
def modes(K):
    r=np.array([(i,j) for i in range(-2*K,2*K+1) for j in ((0,) if LAT else range(-2*K,2*K+1)) if i*i+j*j+i*j<=K*K]); q=(r*r).sum(1)+r[:,0]*r[:,1]; return r[np.lexsort((r[:,1],r[:,0],q))]
class Data:
    def __init__(o,f):
        global LAT
        Z=np.load(f); o.Z=Z; LAT=o.lat=int(Z['lat']); o.k2=Z['k2'][0]/Z['k2'][1]; o.k=np.sqrt(o.k2); o.A=Z['A'];o.B=Z['B'];o.R=(o.A.shape[0]-1)//2; o.eA=float(Z['eA']);o.eB=float(Z['eB'])
        g=np.arange(-o.R,o.R+1); I,J=np.meshgrid(g,g,indexing='ij'); o.aq=np.sqrt(I*I+J*J+I*J+0.); aA,aB=abs(o.A),abs(o.B); o.nA,o.nB=aA.sum()*(1+1e-9),aB.sum()*(1+1e-9)
        # operator norm of the error of M (scaled variables): table errors, and rounding of the constants
        o.epsM=(4+sig/s)*o.eA+(4*s+sig)*o.eB+20*U*((4+sig/s)*(c+o.nA)+(4*s+sig)*o.nB)
        # Lambda: upper bound of the largest eigenvalue of [[-c-4A,(c-A-4B)/(2 sqrt d)],[.,-B/d]] over the whole cell
        n=512; F=np.zeros((n,n)); F[np.ix_(g%n,g%n)]=o.A; a=np.fft.fft2(F).real; F[np.ix_(g%n,g%n)]=o.B; b=np.fft.fft2(F).real
        a11=-c-4*a; a22=-b/d; a12=(c-a-4*b)/(2*np.sqrt(d)); lam=float(((a11+a22)/2+np.sqrt(((a11-a22)/2)**2+a12**2)).max())
        w=(abs(I)+abs(J))*np.pi/n; o.lamgrid=lam; o.Lam=(lam+4.5*((aA*w).sum()+o.eA)+3*((aB*w).sum()+o.eB))*(1+1e-9)+1e-9; o.cache={}
    def tails(o,K): m=o.aq>K; return o.A[m].__abs__().sum()*(1+1e-9),abs(o.B[m]).sum()*(1+1e-9)
    def mu(o,K): a,b=o.tails(K); return (4+sig/s)*a+(4*s+sig)*b              # operator norm of the part of M with |G-G'|>K (lattice units)
    def toep(o,r,q):                                                          # blocks A_{G-G'}, B_{G-G'}
        i=r[:,0][:,None]-q[:,0][None,:]; j=r[:,1][:,None]-q[:,1][None,:]; ok=(abs(i)<=o.R)&(abs(j)<=o.R); i=np.where(ok,i+o.R,0); j=np.where(ok,j+o.R,0); return np.where(ok,o.A[i,j],0),np.where(ok,o.B[i,j],0)
    def M(o,r,q,same):
        A,B=o.toep(r,q); I=np.eye(len(r)) if same else 0.; X=np.empty((2*len(r),2*len(q))); n,m=len(r),len(q)
        X[:n,:m]=-c*I-4*A; X[:n,m:]=-4*s*B; X[n:,:m]=(sig/s)*(c*I-A); X[n:,m:]=-sig*B; return X
    def blocks(o,KB,KT):
        if (KB,KT) not in o.cache:
            o.cache.clear(); m=modes(KT); q=(m*m).sum(1)+m[:,0]*m[:,1]; nb=int((q<=KB*KB).sum()); N,T=m[:nb],m[nb:]
            o.cache[(KB,KT)]=(N,T,o.M(N,N,True))
        return o.cache[(KB,KT)]
cart=lambda r,k: (k*(r[:,0]+r[:,1]/2.),k*(r[:,1]*R3))
def posdef(F,shift):                                                          # proves F - shift*I > 0 for the symmetric float matrix F
    n=len(F); sh=shift+gam(n+2)*1.1*abs(np.diag(F)).sum()+1e-280; X=F.copy(); X[np.arange(n),np.arange(n)]-=sh*(1+4*U)+4*U*abs(np.diag(F)).max()
    try: L=cholesky(X,lower=True,overwrite_a=True,check_finite=False); return bool(np.isfinite(np.diag(L)).all() and (np.diag(L)>0).all())
    except LinAlgError: return False
def critical(L,nc):                                                          # floating point: basis of the nc-dimensional critical invariant subspace, right and left
    n=len(L); F=lu_factor(L-1e-7*np.eye(n),check_finite=False); X=np.random.default_rng(1).standard_normal((n,nc+4)); Y=X.copy()
    for t in range(14): X=np.linalg.qr(lu_solve(F,X,check_finite=False))[0]; Y=np.linalg.qr(lu_solve(F,Y,trans=1,check_finite=False))[0]
    G=np.linalg.solve(Y.T@X,Y.T@(L@X)); w,S=np.linalg.eig(G); i=np.argsort(-w.real)[:nc]; S=S[:,i]; S=np.linalg.qr(np.c_[S.real,S.imag] if abs(w[i].imag).max()>1e-12 else S.real)[0][:,:nc]
    G=np.linalg.solve(X.T@Y,X.T@(L.T@Y)); w,Z=np.linalg.eig(G); i=np.argsort(-w.real)[:nc]; Z=Z[:,i]; Z=np.linalg.qr(np.c_[Z.real,Z.imag] if abs(w[i].imag).max()>1e-12 else Z.real)[0][:,:nc]
    Ph=np.linalg.qr(X@S)[0]; Ps=Y@Z; return Ph,Ps@np.linalg.inv(Ph.T@Ps)
def form(o,xi,rho,verts,KB,KT,m,rank=None,tailm=0.,full=False,crit=0,theta0=4.):
    """proves  -Re<V,P(L_{xi+delta} - rank)V> >= m |V_N|_H^2 (+ tailm |V_T|_H^2)  for all delta in conv(verts), |delta|<=rho."""
    N,T,MNN=o.blocks(KB,KT); n=len(N); gx,gy=cart(N,o.k); gx=gx+xi[0]; gy=gy+xi[1]; q=gx*gx+gy*gy
    H=np.r_[q+1,s*s*d*(q+1)]; dd=1/np.sqrt(H); L=MNN.copy(); ii=np.arange(2*n); DQ=np.r_[np.ones(n),D*np.ones(n)]; L[ii,ii]-=DQ*np.r_[q,q]
    if rank is not None: L-=rank[0]@rank[1].T                                 # rank[0], rank[1]: 2n x 2 float matrices, supported in N
    if crit:                                                                 # P = theta0 Psi Psi^T + Q^T P1 Q: critical directions carry weight O(1), not 1/|lambda|
        Ph,Ps=critical(L,crit); P=solve_continuous_lyapunov((L-Ph@Ps.T).T,-2*np.diag(H)); X=P@Ph; P=P-X@Ps.T-Ps@X.T+Ps@(Ph.T@X)@Ps.T+theta0*Ps@Ps.T
    else: P=solve_continuous_lyapunov(L.T,-2*np.diag(H))
    if rank is not None:                                                     # P commutes exactly with G -> -G
        at={tuple(z):i for i,z in enumerate(N.tolist())}; J_=np.array([at[(-z[0],-z[1])] for z in N.tolist()]); J_=np.r_[J_,n+J_]; P=(P+P[np.ix_(J_,J_)])/2
    P=(P+P.T)/2; Xa=dd[:,None]*P; nXa=fro(Xa); Ld=L*dd; F=-(Xa@Ld); err=gam(2*n)*nXa*(fro(Ld)+(fro(rank[0])*fro(rank[1]*dd[:,None]) if rank is not None else 0))
    tx,ty=cart(T,o.k); qT=(tx+xi[0])**2+(ty+xi[1])**2; theta=(nXa+1)*o.epsM*(1+1e-9); ql=(qT-2*rho*np.sqrt(qT))*(1-1e-12)
    t=ql-o.Lam-theta-tailm*(ql+1); Kq=(o.k*KT-np.hypot(*xi)-rho); t2=(Kq*Kq)*(1-tailm)-o.Lam-theta-tailm
    if min(t.min(),t2)<=0: return dict(ok=False,why='tail')
    F=(F+F.T)/2; nt=len(T); nC2=0.; err+=2*theta
    for i in range(0,nt,CH):                                                  # coupling to the tail modes |G| <= KT, in chunks: F -= C C^T
        T1=T[i:i+CH]; t1=t[i:i+CH]; h=len(T1); tau=np.r_[1/np.sqrt(t1),1/(s*np.sqrt(d*t1))]; PT=np.r_[np.ones(h),np.full(h,s*s/sig)]
        Y=o.M(N,T1,False)*tau; Zt=(dd[:,None]*(o.M(T1,N,False).T*PT))*tau; C=(Xa@Y+Zt)/2; nC=fro(C); eC=gam(2*n)*(nXa*fro(Y)+fro(Zt)); CC=C@C.T; F-=(CC+CC.T)/2; del CC
        err+=2*nC*eC+eC*eC+gam(2*h)*nC*nC; nC2+=nC*nC
    err+=gam(2*nt//CH+2)*(nC2+fro(F))
    # coupling to |G| > KT: columns scaled by 1/sqrt(t2) (u) and 1/(s sqrt(d t2)) (v)
    # shell s of N (|G| in [s,s+1)) meets the modes |G'| > KT only through coefficients with |G-G'| > KT-s-1
    sh=np.floor(np.sqrt(N[:,0]**2+N[:,1]**2+N[:,0]*N[:,1])+1e-9).astype(int); cu,cv_=(Xa[:,:n]**2).sum(0),(Xa[:,n:]**2).sum(0); rd=np.sqrt(d); e3=0.
    for s_ in set(sh.tolist()):
        ta,tb=o.tails(KT-s_-1); h=sh==s_; e3+=np.sqrt(cu[h].sum())*(4*ta+4*tb/rd)+np.sqrt(cv_[h].sum())*(sig/s*ta+sig*tb/(s*rd))+(5*ta+5*tb)*dd[:n][h].max()
    e3=(e3/2/np.sqrt(t2)*(1+1e-9))**2; err+=e3
    lin=[]; 
    for g in (gx,gy):
        W=Xa*(DQ*np.r_[2*g,2*g]*dd); lin.append((W+W.T)/2)
    W=Xa*(DQ*dd); lq=(W+W.T)/2; err+=gam(2)*(nXa*fro(Ld)+rho*(fro(lin[0])+fro(lin[1]))+rho*rho*fro(lq)+fro(F))
    ok=posdef(P,0.) and all(posdef(F+v[0]*lin[0]+v[1]*lin[1]+s2*lq,m+err) for v in verts for s2 in ((0.,rho*rho*(1+1e-12)) if rho>0 else (0.,)))
    r=dict(ok=ok,err=err,e3=e3,theta=theta,nXa=nXa,n=2*n,why='' if ok else 'chol')
    if full: r.update(P=P,H=H,dd=dd,lin=lin,lq=lq,N=N,T=T,F=F)
    elif not ok: r['center']=posdef(F,m+err)
    return r
def choose(r): return (9,33) if r>0.12 else (11,35) if r>0.045 else (13,38)
def main():
    o=Data(sys.argv[1]); xi0=float(sys.argv[2]); hi=float(sys.argv[3]) if len(sys.argv)>3 else 1e9; k=o.k; t0=time.time(); m=1e-6; nc=1 if o.lat else 2
    print('k %.6f Lam %.3f (grid %.3f) epsM %.2e'%(k,o.Lam,o.lamgrid,o.epsM),flush=True)
    # triangle 0,(k/2,0),(k/2,k/(2 sqrt3)): boxes in units of k
    # stripes: [0,k/2] x [0,Y], and |xi_y| >= Y by the tail estimate alone
    h=1/16; Y=int(np.ceil(np.sqrt(o.Lam+2*o.epsM+1e-3)/k/h))+1 if o.lat else 5; todo=[(i*h+h/2,j*h+h/2,h/2) for i in range(8) for j in range(Y)]
    if o.lat: assert (Y*h*k)**2*(1-1e-9)>o.Lam+2*o.epsM; print('xi_y up to %.4f k'%(Y*h))
    done=0; bad=0; big=0
    while todo:
        x,y,r=todo.pop()
        if not o.lat and y-r>(x+r)*0.57735026919*(1+1e-9)+1e-12: continue
        if np.hypot(x+r,y+r)*k*(1+1e-12)<=xi0: continue
        near=np.hypot(max(x-r,0),max(y-r,0)); R=np.hypot(x,y)
        if near*k*(1-1e-12)>=hi: continue
        if r>(0.13 if o.lat or R>0.04 else 0.09 if R>0.018 else 0.045)*R and r>1e-4: todo+=[(x+a*r/2,y+b*r/2,r/2) for a in (-1,1) for b in (-1,1)]; continue
        K=((20,62) if R>0.12 else (28,72)) if o.lat else choose(R*k); res=None
        for add in (0,1,2,4):
            res=form(o,(x*k,y*k),r*k*np.sqrt(2)*(1+1e-12),[(a*r*k*(1+1e-12),b*r*k*(1+1e-12)) for a in (-1,1) for b in (-1,1)],K[0]+add,K[1]+add,m,crit=nc if R<0.33 or not o.lat else 0,theta0=10. if R>0.33 else 4. if o.lat else 6.)
            if res['ok'] or res.get('center'): break
        if res['ok']:
            done+=1; big=max(big,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss); print('CELL %.8f %.8f %.8f KB %d |dP| %.2e err %.1e t %.0f'%(x,y,r,K[0]+add,res['nXa'],res['err'],time.time()-t0),flush=True)
        elif r<2e-4 or not res.get('center'): bad+=1; print('FAIL %.8f %.8f %.8f %s'%(x,y,r,res['why']),flush=True); 
        else: todo+=[(x+a*r/2,y+b*r/2,r/2) for a in (-1,1) for b in (-1,1)]
        if bad>5: break
    print('RESULT stab %s cells %d bad %d |xi| from %g to %g time %.0f rss %.0f'%('PASS' if bad==0 else 'FAIL',done,bad,xi0,hi,time.time()-t0,big/(1e6 if sys.platform=='darwin' else 1e3)))
if __name__=="__main__": main()
