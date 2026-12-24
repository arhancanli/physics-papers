# floating-point test, raw test of the section on small xi: the energy |alpha|^2 + mu <W,PW> as ONE quadratic form on a finite set of modes; largest a with d/dt energy <= -2 a |xi|^2 energy.  usage: test_energy.py DATA.npz K KB mu kappa XI...
import sys,os,numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import stab; from stab import *; from scipy.linalg import solve_continuous_lyapunov,eigh
o=Data(sys.argv[1]); KK=int(sys.argv[2]); KB=int(sys.argv[3]); mu=float(sys.argv[4]); kap=float(sys.argv[5]); k=o.k; nc=1 if o.lat else 2; E=modes(KK); m=len(E); Z=o.Z; UU={tuple(z):(x,y) for z,x,y in zip(Z['m'].tolist(),Z['u'],Z['v'])}; ex,ey=cart(E,k); q=ex**2+ey**2; DQ=np.r_[np.ones(m),D*np.ones(m)]
M=o.M(E,E,True); L0=M-np.diag(DQ*np.r_[q,q]); uh=np.array([UU.get(tuple(z),(0,0)) for z in E.tolist()]); Phi=np.stack([np.r_[g*uh[:,0],g*uh[:,1]/s] for g in (ex,ey)[:nc]],1)
print('modes %d, |L0 Phi| %.1e (cut)'%(m,np.linalg.norm(L0@Phi)))
U_,S_,V_=np.linalg.svd(L0) if m<400 else (None,None,None)
if m<400: Psi=U_[:,-nc:]; Ph=V_[-nc:].T
else:
    F=lu_factor(L0-1e-6*np.eye(2*m)); X=Phi.copy(); Y=Phi.copy()
    for t in range(4): X=np.linalg.qr(lu_solve(F,X))[0]; Y=np.linalg.qr(lu_solve(F,Y,trans=1))[0]
    Ph,Psi=X,Y; del F
Ph=Ph@np.linalg.lstsq(Ph,Phi,rcond=None)[0]; Psi=Psi@np.linalg.inv(Ph.T@Psi); n=int((o.k2*0+(E*E).sum(1)+E[:,0]*E[:,1]<=KB*KB).sum()); ii=np.r_[np.arange(n),m+np.arange(n)]
B=L0-kap*Ph@Psi.T; HN=np.r_[q[:n]+1,s*s*d*(q[:n]+1)]; PN=solve_continuous_lyapunov(B[np.ix_(ii,ii)].T,-2*np.diag(HN)); P=np.diag(np.r_[np.ones(m),np.full(m,s*s/sig)]); P[np.ix_(ii,ii)]=(PN+PN.T)/2
NN=[-2*np.r_[g,D*g] for g in (ex,ey)]; ch=[-np.linalg.solve(B,x[:,None]*Ph) for x in NN]; E1=Psi.T@(DQ[:,None]*Ph)-Psi.T@(NN[0][:,None]*ch[0]); print('E(e1)',np.array2string(E1,precision=5),'  <Psi,DD Phi>',np.array2string(np.diag(Psi.T@(DQ[:,None]*Ph)),precision=5))
for x in map(float,sys.argv[6:]):
    for th in ((0.,.3,.8,1.2,np.pi/2) if o.lat else (0.,.26,.5236)):
        e=(np.cos(th),np.sin(th)); L=L0+x*np.diag(e[0]*NN[0]+e[1]*NN[1])-x*x*np.diag(DQ); T=Ph+x*(e[0]*ch[0]+e[1]*ch[1]); Q=np.eye(2*m)-T@Psi.T; En=Psi@Psi.T+mu*Q.T@P@Q; G=En@L; G=(G+G.T)/2; En=(En+En.T)/2
        w=eigh(G,En,eigvals_only=True,subset_by_index=[2*m-2,2*m-1]); print('xi %.3f angle %.2f: decay rate of the energy norm / xi^2 >= %.4f'%(x,th,-w[-1]/x/x),flush=True)
