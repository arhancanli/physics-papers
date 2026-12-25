# cell-wise certificates for the core: T_j + rho_j S_{j-1} - S_j - delta_j >= 0 (Cholesky), three quadratic forms
import numpy as np, sys, os, time, resource
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *; from ubar import *
from scipy.linalg import cholesky, solve_triangular, LinAlgError
S=sys.argv[1]; R1=float(sys.argv[2]); R2=float(sys.argv[3]); M=int(sys.argv[4]); nb=int(sys.argv[5]); qlo=float(sys.argv[6]); qhi=float(sys.argv[7]); C0=float(sys.argv[8]); Cs=float(sys.argv[9]); tau2=float(sys.argv[10]); mlo=int(sys.argv[11]); CD=float(sys.argv[12]); Mb=40; t0=time.time()
ub=Ubar(S); h=.5; J=int(round((R2-1)/h)); ub.extend(J); om=ub.om; a,b,e=ub.p; N=2*M+1; Nt=2*(Mb*2+M)+10; Nt+=Nt%2; th=2*np.pi*np.arange(Nt)/Nt
mm=np.r_[0,np.repeat(np.arange(1,M+1),2)]; C=np.zeros((Nt,N)); C[:,0]=1/np.sqrt(2*np.pi); C[:,1::2]=np.cos(np.outer(th,np.arange(1,M+1)))/np.sqrt(np.pi); C[:,2::2]=np.sin(np.outer(th,np.arange(1,M+1)))/np.sqrt(np.pi)
T=np.zeros((N,N)); K=np.zeros((N,N)); K[0,0]=1
for m in range(1,M+1): c,d=2*m-1,2*m; T[d,c]=-m;T[c,d]=m; z=1/(1-1j*om*m); K[c,c]=K[d,d]=z.real;K[d,c]=-z.imag;K[c,d]=z.imag
CT=om*C@T; CK=C@K; wt=np.sqrt(2*np.pi/Nt); km=1/(1-1j*om*np.arange(Mb+1)); R=Rad(nb,h,72); RU=Rad(ub.nb,h,72); nr_=nb+4
def perron(X):  # upper bound of the norm of a nonnegative symmetric matrix (Collatz-Wielandt)
    v=np.ones(len(X)); 
    for i in range(30): v=X@v+1e-6*v.max(); v/=v.max()
    return ((X@v)/v).max()*(1+1e-10)
PL=np.linalg.norm(np.abs(R.LP*np.sqrt(R.wq)),2)*np.linalg.norm(np.abs(C*wt),2)*1.01
def coef(u,v): return fu(u,v,ub.p),fv(u,v,ub.p)
def cellmat(j):
    r=1+h*(j-1)+h/2*(R.x+1); z=ub.poly(RU,j)[:,:Mb+1]/np.sqrt(r)[:,None]; nu,nv=coef(grid(z,Nt),grid(z*km,Nt)); XX=np.zeros((nr_*N,)*2); Va=np.ones(nr_*N); Xs=np.zeros((nr_*N,)*2); P=np.empty((len(r),N,nr_*N)); F2=0.
    for i in range(len(r)):
        pot=(.25-mm**2)/r[i]**2; A=nu[i][:,None]*C+nv[i][:,None]*CK+CT+C*pot; w=wt*np.sqrt(R.wq[i]); Xi=(w*(A[:,None,:]*R.B0[None,:,i,None]+C[:,None,:]*R.B2[None,:,i,None])).reshape(Nt,-1); XX+=Xi.T@Xi; P[i]=(C*wt).T@Xi; Xi=(w*(np.abs(A)[:,None,:]*np.abs(R.B0[None,:,i,None])+np.abs(C)[:,None,:]*np.abs(R.B2[None,:,i,None]))).reshape(Nt,-1); Xs+=Xi.T@Xi
        Aa=np.abs(nu[i][:,None]*C)+np.abs(nv[i][:,None]*CK)+np.abs(CT)+np.abs(C*pot); F2+=2*w*w*((Aa**2).sum()*(R.B0[:,i]**2).sum()+(C**2).sum()*(R.B2[:,i]**2).sum())
    H=np.tensordot(R.LP*np.sqrt(R.wq),P,axes=(1,0)).reshape(R.nP*N,nr_*N)
    Zm=np.kron((R.B0*R.wq)@R.B0.T,np.eye(N)); return XX,H,Zm,perron(Xs),(nu.min(),nu.max(),np.abs(nv).max())
def cell0(D0=32):
    D=Disk0(D0,M,h,80); DU=Disk0(ub.D0,max(M,Mb),h,80); z=ub.disk(DU)[:,:Mb+1]; nu,nv=coef(grid(z,Nt),grid(z*km,Nt)); off=np.cumsum([0]+[D.nbb(m) for m in mm]); nc=off[-1]; nq=len(D.r)
    nx=nc+1+2*N; Zv=np.zeros((nq,nx)); Lv=np.zeros((nq,nx)); lab=np.full(nx,-1); F2=0.
    for n in range(N):
        m=mm[n]; cols=np.r_[np.arange(off[n],off[n+1]),nc+1+n,nc+1+N+n]; lab[cols]=n; Zv[:,cols]=(np.sqrt(D.w)*D.q[m]).T; Lv[:,cols]=(np.sqrt(D.w)*D.l[m]).T
    ofr=np.cumsum([0]+[D.nbb(m)+1 for m in mm]); g=np.zeros(ofr[-1])
    for n in range(N):
        m=mm[n]; k=min(D.nbb(m)+1,ub.g0.shape[1]); v=ub.g0[m][:k]; g[ofr[n]:ofr[n]+k]=np.sqrt(2*np.pi)*v.real if n==0 else 2*np.sqrt(np.pi)*(v.real if n%2 else -v.imag)
    gm=np.stack([g[ofr[n]:ofr[n+1]]@D.Z[mm[n]]*np.sqrt(D.w) for n in range(N)],1); XX=np.zeros((nx,nx)); Xs=np.zeros((nx,nx)); P=np.empty((nq,N,nx)); lb=np.where(lab<0,0,lab)
    for i in range(nq):
        A=nu[i][:,None]*C+nv[i][:,None]*CK+CT; Aa=np.abs(nu[i][:,None]*C)+np.abs(nv[i][:,None]*CK)+np.abs(CT); Xi=wt*(A[:,lb]*Zv[i]+C[:,lb]*Lv[i]); Xi[:,nc]=-(C@gm[i])*wt
        F2+=2*wt*wt*(((Aa**2).sum(0)[lb]*Zv[i]**2).sum()+((C**2).sum(0)[lb]*Lv[i]**2).sum())+4*(Xi[:,nc]**2).sum(); XX+=Xi.T@Xi; P[i]=(C*wt).T@Xi; Xi=wt*(np.abs(A)[:,lb]*np.abs(Zv[i])+np.abs(C)[:,lb]*np.abs(Lv[i])); Xi[:,nc]=np.abs(C@gm[i])*wt; Xs+=Xi.T@Xi
    H=np.concatenate([(D.Z[mm[n]]*np.sqrt(D.w))@P[:,n,:] for n in range(N)]); lo=np.concatenate([(np.arange(D.nbb(m)+1)<=5)&(m<=mlo) for m in mm])
    return XX,H,(Zv.T@Zv)*(lab[:,None]==lab[None,:]),perron(Xs),(nu.min(),nu.max(),np.abs(nv).max()),nc+1,lo,np.linalg.norm(g)
def adj():
    # direction kept from the constant row of the last cell: any unit vector is allowed; numerical adjoint phase vector
    z=np.load(S.replace('ub0','sp1')) if False else None
    from kt import series2
    n=256; Q=np.fft.irfft(np.pad(ub.qh[0],(0,n//2+1-len(ub.qh[0])))*n,n=n); from train import ops,Kop
    _,D1,D2=ops(n); KK=Kop(n,om); V=KK@Q; B0=ub.k**2*D2+om*D1+np.diag(fu(Q,V,ub.p))+fv(Q,V,ub.p)[:,None]*KK; ad=np.linalg.svd(B0)[0][:,-1]
    ph=(ub.a[0]*R2+ub.a[1]*np.log(R2)-sum(ub.a[j]*R2**(1-j)/(j-1) for j in range(2,len(ub.a))))+ub.t0; f=np.fft.fft(ad)/n; d=np.zeros(N); d[0]=f[0].real
    for m in range(1,M+1): z=f[m]*np.exp(1j*m*ph)*np.sqrt(2); d[2*m-1]=z.real; d[2*m]=-z.imag
    return d/np.linalg.norm(d)
def chol_err(A): # backward error of Cholesky and of the additions: |E|<=gamma_{n+2}|L||L^T|, | |L||L^T| |<=n^0.5.. bounded through the trace
    return 1.01*(len(A)+3)*eps*np.abs(np.diag(A)).sum()
names=['q','C','s','D']; St={n:None for n in names}; mar={n:1e99 for n in names}; bad={}; rng=[1e9,-1e9,0]; lw=logWp(1+h*(np.arange(J+1)-.5)); lw[0]=0.; eps=2.**-53; n_rows=[]; n_cols=[]
for j in range(J+1):
    if j==0: XX,H,Zm,F2,rg,nl,lo,ng=cell0(); npts=80*Nt
    else: XX,H,Zm,F2,rg=cellmat(j); nl=(nb+2)*N; lo=np.repeat(np.arange(R.nP)<=7,N)&np.tile(mm<=mlo,R.nP); npts=72*Nt
    rng=[min(rng[0],rg[0]),max(rng[1],rg[1]),max(rng[2],rg[2])]; inner=(j==0) or (1+h*j<=R1+1e-9)
    if j==J: d=adj(); XX=XX[:nl,:nl]; H=H[:,:nl]; Zm=Zm[:nl,:nl]; H=np.vstack([d@H[:N],H[N:]]); lo=np.r_[False,lo[N:]]
    HH=H.T@H; wrow=np.where(lo,qlo**2,qhi**2) if inner else np.full(H.shape[0],max(qhi**2,tau2*np.exp(-(R2-(1+h*(j-.5)))*.7))); rho=np.exp(2*(lw[j-1]-lw[j])) if j else 0.; n_rows.append(H.shape[0]); n_cols.append(nl)
    for nm in names:
        if nm in bad: continue
        if nm=='q': A=(H.T*wrow)@H+HH-XX; cm=wrow.max()+2
        elif nm=='C': c=C0**2 if inner else max(C0**2,tau2); A=c*HH-Zm; cm=c+1
        elif nm=='D': c=CD**2 if inner else max(CD**2,tau2); A=c*HH-Zm*np.exp(-lw[j]); cm=c+1
        else: c=Cs**2 if inner else max(Cs**2,tau2); A=c*HH; cm=c+1
        if nm=='s' and j==0: A[nl-1,nl-1]-=1.
        A=(A+A.T)/2
        if St[nm] is not None: A[:2*N,:2*N]+=rho*St[nm]
        de=cm*((Nt+90)*eps*1.01+2000*eps+2*PL*(Nt+90)*eps)*F2   # rounding: Gram sums, entries of X (1.2e-13 relative), two-stage projection H
        n=A.shape[0]; de+=chol_err(A)
        try:
            if j<J:
                L=cholesky(A[:nl,:nl]-2*de*np.eye(nl),lower=True); Y=solve_triangular(L,A[:nl,nl:],lower=True); Sj=A[nl:,nl:]-Y.T@Y; Sj=(Sj+Sj.T)/2-8*de*np.eye(2*N); A[nl:,nl:]-=Sj; St[nm]=Sj
            cholesky(A-de*np.eye(n),lower=True); mar[nm]=min(mar[nm],1/de)
        except LinAlgError: bad[nm]=(j,round(1+h*(j-.5),2),'de %.1e'%de)
    if j%20==0: print('cell',j,'F2 %.2e'%F2,'delta %.1e'%de,'time %.0f'%(time.time()-t0),'failed',bad,flush=True)
print('omega %.15f k %.12f R1 %g R2 %g M %d nb %d q_lo %g (|m|<=%d) q_hi %g C0 %g Cs %g tau2 %g CD %g'%(om,ub.k,R1,R2,M,nb,qlo,mlo,qhi,C0,Cs,tau2,CD)); print('f_u in [%.3f,%.3f], |f_v|<=%.3f on the nodes; |g0|=%.12f'%(*rng,ng),'rss %.0f MB time %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,time.time()-t0))
tc=sum([H_ for H_ in n_cols]); print('rows of H',sum(n_rows),'columns',tc); bad.update({} if tc==sum(n_rows) else {'square':0}); print('RESULT core', 'PASS' if not bad else 'FAIL',bad)
