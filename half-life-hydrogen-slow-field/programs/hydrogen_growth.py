# Growth rates over one half cycle for the true three-dimensional hydrogen atom (m = 0, Laguerre basis) with complex charge X - i tau. Floating point, no
# part of the proofs. Test of Lemma 5.2: one state grows with the rate tau, all others at most with about tau/4. A finite basis has artefacts at high energy.
# arguments: F omega X tau*T radial_functions l_max basis_exponent dt
import numpy as np, os, resource, sys, time
from scipy.special import eval_genlaguerre, gammaln
from scipy.linalg import eigh
F,w,X,tauT,nr,lm,lam,dt=[float(a) for a in (sys.argv[1:] if len(sys.argv)>1 else ['0.002','0.01','1','0.5','60','3','0.18','0.1'])]
nr=int(nr); lm=int(lm); T=np.pi/w; tau=tauT/T; n=nr*(lm+1)
# quadrature on r: Gauss-Legendre panels
xg,wg=np.polynomial.legendre.leggauss(40); ed=np.r_[0,np.geomspace(0.2,1,3),np.arange(2,6,1),np.arange(6,(4*nr+60)/(2*lam),4/ (2*lam)*2)]
r=np.concatenate([(b-a)/2*xg+(a+b)/2 for a,b in zip(ed[:-1],ed[1:])]); W=np.concatenate([(b-a)/2*wg for a,b in zip(ed[:-1],ed[1:])])
phi=[];dphi=[]
for l in range(lm+1):
  a=2*l+2; x=2*lam*r; P=[];D=[]
  for k in range(nr):
    N=np.exp(.5*(np.log(2*lam)+gammaln(k+1)-gammaln(k+a+1))); L=eval_genlaguerre(k,a,x); dL=-eval_genlaguerre(k-1,a+1,x) if k else 0*x
    e=np.exp(-x/2+(l+1)*np.log(x)); P.append(N*e*L); D.append(N*2*lam*(e*((l+1)/x-.5)*L+e*dL))
  phi.append(np.array(P)); dphi.append(np.array(D))
S=max(abs((phi[l]*W)@phi[l].T-np.eye(nr)).max() for l in range(lm+1))
K=np.zeros((n,n)); B=np.zeros((n,n)); U=np.zeros((n,n)); par=np.repeat([(-1)**l for l in range(lm+1)],nr)
for l in range(lm+1):
  s=slice(l*nr,(l+1)*nr); K[s,s]=.5*((dphi[l]*W)@dphi[l].T+l*(l+1)*(phi[l]*W/r**2)@phi[l].T); B[s,s]=(phi[l]*W/r)@phi[l].T
  if l<lm:
    c=(l+1)/np.sqrt((2*l+1)*(2*l+3)); s2=slice((l+1)*nr,(l+2)*nr); M=c*(phi[l]*W*r)@phi[l+1].T; U[s,s2]=M; U[s2,s]=M.T
e0=eigh(K-B,eigvals_only=True)
u,Vu=np.linalg.eigh(U); ns=int(round(T/dt)); h=T/ns
def half(Z):
  G=np.zeros((n,n),complex)
  for l in range(lm+1):
    s=slice(l*nr,(l+1)*nr); ev,R=np.linalg.eig(K[s,s]-Z*B[s,s]); G[s,s]=(R*np.exp(-.5j*h*ev))@np.linalg.inv(R)
  G2=Vu.T@G@G@Vu; A=Vu.T@G.astype(complex)
  for j in range(ns):
    t=-T/2+(j+.5)*h; A=np.exp(1j*h*F*np.cos(w*t)*u)[:,None]*A
    A=G2@A if j<ns-1 else (G@Vu)@A
  return par[:,None]*A
t0=time.time(); ev,Ev=np.linalg.eig(half(X-1j*tau)); nm=(abs(Ev)**2).sum(0)
en=np.einsum('ij,ij->j',Ev.conj(),(K-B)@Ev).real/nm; gs=eigh(K-X*B)[1][:,0]; ov=abs(gs@Ev)**2/nm; g0=np.log(abs(ev))/(tau*T)
# finite basis: states at the top of the momentum range sit on the nucleus (artefact, absent in L^2(R^3)); keep mean energy < Emax
Emax=1.0; keep=en<Emax; i0=ov.argmax(); print('ground state: overlap %.4f rate %.4f; dropped %d of %d states with energy > %g'%(ov[i0],g0[i0],(~keep).sum(),n,Emax))
keep[i0]=False; print("states with rate > 0.27: (rate, mean energy)",[(round(float(x),3),round(float(y),3)) for x,y in zip(g0[keep],en[keep]) if x>.27]); g=np.sort(g0[keep])[::-1]
e1=np.linalg.eigvals(half(X)); 
print('F',F,'w',w,'X',X,'overlap error %.1e'%S,'levels',np.round(e0[:5],5),'unitarity %.1e'%abs(abs(e1)-1).max())
print('RESULT growth rates/(tau T) of all other states: largest',np.round(g[:7],4),'smallest',np.round(g[-3:],4),'| states with rate > 0.27:',int((g>.27).sum()))
