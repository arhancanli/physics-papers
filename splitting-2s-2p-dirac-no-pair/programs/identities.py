#!/usr/bin/env python3
"""Exact identities of the proof on small matrices (floating point; NOT part of the proof).
 1  the unitary U of Section 2.4 and formula (2.10);  2  g and j;  3  inequality (3.7) by minimisation;
 4  a model with three photon modes and spin 1/2: doublet, pull-through (3.14), the derivative formula (3.29), Lemma 3.2;
 5  the effective equation: E(z)=D+Y with all signs, and (H-z)Psi=T E(z) xi.
--control: a wrong emission part of the coupling. The pull-through formula must then fail."""
import sys
import numpy as np
bad=[]
def need(name,x,tol):
    if not x<tol: bad.append(name)
CONTROL='--control' in sys.argv
from scipy.linalg import expm,sqrtm
from scipy.optimize import minimize
rng=np.random.default_rng(5)
I2=np.eye(2);S=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
Z=np.zeros((2,2));al=[np.block([[Z,s],[s,Z]]) for s in S];be=np.block([[I2,Z],[Z,-I2]]).astype(complex)
dot=lambda M,p:sum(M[i]*p[i] for i in range(3))
om=lambda p:np.sqrt(1+np.dot(p,p))
def w(p): o=om(p);return ((1+o)*np.eye(4)+be@dot(al,p))/np.sqrt(2*o*(1+o))
def j(p,q): W,X=w(p),w(q).conj().T;return [(W@a@X)[:2,:2] for a in al]
# 1. U, (2.8) to (2.10) for finite matrices with a spectral gap at 0
n=40;A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));A=A+A.conj().T
Q,_=np.linalg.qr(A);d=np.concatenate([1+rng.random(n//2)*3,-1-rng.random(n//2)*3]);D0=Q@np.diag(d)@Q.conj().T
B=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));B=B+B.conj().T;V=0.3*B/np.linalg.norm(B,2);D=D0+V
def pp(M): e,v=np.linalg.eigh(M);v=v[:,e>0];return v@v.conj().T
Pp,P0=pp(D),pp(D0);K=Pp-P0;Id=np.eye(n);Mi=np.linalg.inv(sqrtm(Id-K@K));U=Mi@(P0@Pp+(Id-P0)@(Id-Pp))
aD=sqrtm(D@D);f=P0@rng.normal(size=n);g=P0@rng.normal(size=n);fh,gh=Mi@f,Mi@g
print('1 U unitary %.1e, U P+=P0 U %.1e, U*f=(1+K)f^ %.1e, (2.10) %.1e, |K|=%.3f'%(np.linalg.norm(U@U.conj().T-Id),np.linalg.norm(U@Pp-P0@U),
 np.linalg.norm(U.conj().T@f-(fh+K@fh)),abs(np.vdot(f,U@D@U.conj().T@g)-np.vdot(fh,D@gh)-np.vdot(K@fh,aD@K@gh)),np.linalg.norm(K,2)))
need('(2.8) to (2.10)',max(np.linalg.norm(U@U.conj().T-Id),np.linalg.norm(U@Pp-P0@U),abs(np.vdot(f,U@D@U.conj().T@g)-np.vdot(fh,D@gh)-np.vdot(K@fh,aD@K@gh))),1e-10)
# 2. g(p,q), g(p,p)=1, j(p,p)=p/omega, j(p,q)*=j(q,p), kk(p,p)=0
p,q=rng.normal(size=3),rng.normal(size=3);c=lambda p:np.sqrt((1+om(p))/(2*om(p)))
gg=lambda p,q:(w(p)@w(q).conj().T)[:2,:2]
gf=c(p)*c(q)*(I2+(np.dot(p,q)*I2+1j*dot(S,np.cross(p,q)))/((1+om(p))*(1+om(q))))
print('2 g formula %.1e, g(p,p)-1 %.1e, j(p,p)-p/om %.1e, j*(p,q)-j(q,p) %.1e'%(np.linalg.norm(gg(p,q)-gf),np.linalg.norm(gg(p,p)-I2),
 max(np.linalg.norm(j(p,p)[i]-p[i]/om(p)*I2) for i in range(3)),max(np.linalg.norm(j(p,q)[i].conj().T-j(q,p)[i]) for i in range(3))))
need('g formula',np.linalg.norm(gg(p,q)-gf),1e-12)
# 3. inequality (E): minimum of Re d/dt omega(P-tn) over |P|<=1/4 complex, t>=0
def fE(x):
    R=x[:3]+1j*x[3:6];nn=np.linalg.norm(x[:6]);R=R/4/max(1,nn);m=x[6:9]/np.linalg.norm(x[6:9]);t=x[9]**2;y=R-t*m
    o=np.sqrt(1+np.dot(y,y));return (np.dot(-m,y)/o).real
best=min(minimize(fE,rng.normal(size=10),method='Nelder-Mead',options=dict(maxiter=4000,xatol=1e-9,fatol=1e-11)).fun for _ in range(40))
need('(3.7)',-best,.5)
print('3 inequality (3.7): min Re d/dt omega = %.4f (needed > -0.5)'%best)
# 4. truncated model: 3 photon modes, spin 1/2, n<=nm per mode; pull-through (3.14), (3.25), (3.26), derivative formula (3.29), Lemma 3.2, scalar doublet
nm=6;L=nm+1;ks=np.array([[.11,.05,-.03],[-.06,.13,.09],[.2,-.21,.15]]);eps=[]
for k in ks: r=rng.normal(size=3);r-=k*np.dot(r,k)/np.dot(k,k);eps.append(r/np.linalg.norm(r))
cp=[.10,.08,.12]; vv=[cp[i]*eps[i] for i in range(3)]
occ=[(a,b,c_) for a in range(L) for b in range(L) for c_ in range(L) if a+b+c_<=nm];ix={o:i for i,o in enumerate(occ)};N=len(occ)
Pf=np.array([sum(o[i]*ks[i] for i in range(3)) for o in occ]);Hf=np.array([sum(o[i]*np.linalg.norm(ks[i]) for i in range(3)) for o in occ])
def ann(i):
    M=np.zeros((N,N))
    for o in occ:
        if o[i]>0: q_=list(o);q_[i]-=1;M[ix[tuple(q_)],ix[o]]=np.sqrt(o[i])
    return np.kron(M,I2)
a_=[ann(i) for i in range(3)]
def blk(fun): # block diagonal operator f(P-P_f)
    M=np.zeros((2*N,2*N),complex)
    for i in range(N): M[2*i:2*i+2,2*i:2*i+2]=fun(i)
    return M
def vj(P,i,left): # v.j(P-Pf,P-Pf-k) (left=0)  or v.j(P-k-Pf,P-Pf) (left=1)
    return blk(lambda m:dot(j(P-Pf[m],P-Pf[m]-ks[i]),vv[i]) if left==0 else dot(j(P-ks[i]-Pf[m],P-Pf[m]),vv[i]))
def H(P):   # --control: the Hermitian conjugate is replaced by a wrong vertex
    M=blk(lambda m:(om(P-Pf[m])+Hf[m])*I2)
    for i in range(3): X=vj(P,i,0)@a_[i];M=M-X-(X.conj().T if not CONTROL else a_[i].T@vj(P,i,1).conj().T@np.diag(np.repeat(Hf,2)>0))
    M=(M+M.conj().T)/2
    return M
P=np.array([.07,-.04,.06]);HP=H(P);e,v=np.linalg.eigh(HP);E=e[0];Pi=v[:,:2]@v[:,:2].conj().T
def OmP(P):
    e,v=np.linalg.eigh(H(P));Pi=v[:,:2]@v[:,:2].conj().T;X=Pi[:,:2];NN=X[:2,:];return e[0],X/np.sqrt(NN[0,0].real),NN
E,O,NN=OmP(P);h=1e-4;u=np.array([.3,.5,-.8]);u/=np.linalg.norm(u)
E1,O1,_=OmP(P+h*u);E2,O2,_=OmP(P-h*u);dO=(O1-O2)/2/h;dE=(E1-E2)/2/h;dH=(H(P+h*u)-H(P-h*u))/2/h
Qp=np.eye(2*N)-O@O.conj().T;k=ks[0];Hk=H(P-k);Rk=np.linalg.inv(Hk+(np.linalg.norm(k)-E)*np.eye(2*N));jk=vj(P,0,1)
low=np.array([sum(o)<=nm-2 for o in occ]).repeat(2)
pt=(a_[0]@HP-((Hk+np.linalg.norm(k)*np.eye(2*N))@a_[0]-jk))[:, np.array([sum(o)<=nm-1 for o in occ]).repeat(2)]
print('4 truncated model with three photon modes, N=%d: doublet split %.1e, gap %.3f, N_P scalar %.1e, 1-N_P=%.3f'%(2*N,e[1]-e[0],e[2]-e[0],np.linalg.norm(NN-NN[0,0]*I2),1-NN[0,0].real))
print('  a) pull-through as matrix %.1e; a_k Omega_P=R_k v.j_k Omega_P %.1e'%(np.linalg.norm(pt),np.linalg.norm(a_[0]@O-Rk@jk@O)))
need('doublet',e[1]-e[0],1e-10);need('pull-through',np.linalg.norm(a_[0]@O-Rk@jk@O),1e-5)
eu=(dH-dE*np.eye(2*N))@O;print('  b) (3.25) %.1e; range in Ran Q_P %.1e'%(np.linalg.norm(eu+(HP-E*np.eye(2*N))@dO),np.linalg.norm(Qp@eu-eu)))
Du=Qp@dO;Rp=np.linalg.pinv(Qp@(HP-E*np.eye(2*N))@Qp,rcond=1e-9);Phi=eu
print('  c) (3.26) %.1e'%np.linalg.norm(Rk@Phi-(Rp@Phi-Rk@(Hk-HP+np.linalg.norm(k)*np.eye(2*N))@Rp@Phi)))
djk=(vj(P+h*u,0,1)-vj(P-h*u,0,1))/2/h;dHk=(H(P-k+h*u)-H(P-k-h*u))/2/h
rhs=Rk@djk@O+Rk@jk@Du-Rk@(dHk-dE*np.eye(2*N))@a_[0]@O
print('  d) derivative formula for a_k D_u %.1e (size %.2e)'%(np.linalg.norm(a_[0]@Du-rhs),np.linalg.norm(rhs)))
need('derivative formula',np.linalg.norm(a_[0]@Du-rhs),1e-4)
s=.05;chi=np.linalg.lstsq(Qp@(HP+(s-E)*np.eye(2*N))@Qp+O@O.conj().T,Phi,rcond=None)[0];chi=Qp@chi
print('  e) Lemma 3.2, formula for a_k chi %.1e'%np.linalg.norm(a_[0]@chi-np.linalg.solve(Hk+(np.linalg.norm(k)-E+s)*np.eye(2*N),a_[0]@Phi+jk@chi)))
# 5. Feshbach identity F(z)=DD+Y with the four terms and signs, and (HH-z)Psi=T F xi
n=60;m=8;herm=lambda s:(lambda X:s*(X+X.conj().T))(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
T,_=np.linalg.qr(rng.normal(size=(n,m))+1j*rng.normal(size=(n,m)));PPt=T@T.conj().T;QQ=np.eye(n)-PPt
X=herm(.3);H00=PPt@X@PPt+QQ@(X+8*np.eye(n))@QQ;VVm,WW=herm(.05),herm(.04);z=-5.;hh=.7
Hd=H00+VVm+hh*np.eye(n);HH=Hd+WW
b=np.linalg.svd(QQ)[0][:,:n-m];inv=lambda M:b@np.linalg.inv(b.conj().T@M@b)@b.conj().T
RR,RRd=inv(HH-z*np.eye(n)),inv(Hd-z*np.eye(n));Ts=T.conj().T
F=Ts@(HH-z*np.eye(n))@T-Ts@HH@RR@HH@T
DD=Ts@(H00+VVm)@T-Ts@VVm@inv(H00+VVm-(z-hh)*np.eye(n))@VVm@T-(z-hh)*np.eye(m)
Y=Ts@WW@T-Ts@WW@RR@VVm@T-Ts@VVm@RR@WW@T-Ts@WW@RR@WW@T+Ts@VVm@RRd@WW@RR@VVm@T
xi=rng.normal(size=m);Psi=T@xi-RR@HH@T@xi
print('5 effective equation (6.3): E(z)=D+Y %.1e;  Lemma 6.1 %.1e'%(np.linalg.norm(F-DD-Y),np.linalg.norm((HH-z*np.eye(n))@Psi-T@F@xi)))
need('effective equation',max(np.linalg.norm(F-DD-Y),np.linalg.norm((HH-z*np.eye(n))@Psi-T@F@xi)),1e-10)
print('RESULT '+('ok' if not bad else 'fail: '+', '.join(bad)))
