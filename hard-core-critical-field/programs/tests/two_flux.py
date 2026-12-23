# Test set two, floating point, written separately from set one: attack on the flux inequality (Section 7). Minimises over A (real) and unit vectors together;
# B = curl A + 2 pi k on one plaquette.  Also the holonomy lemma plaquette by plaquette, a control with the wrong sign of beta, and the duality lemma.
import numpy as np, sys, resource, time
from scipy.optimize import minimize
from math import pi,sqrt
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def en(x,L,N,k,a,kap,parts=False):
    A=x[:2*L*L].reshape(2,L,L); v=x[2*L*L:].reshape(2,L,L,N); v=v[0]+1j*v[1]
    nr=np.sqrt((abs(v)**2).sum(-1,keepdims=True)); p=v/nr
    B=A[0]+np.roll(A[1],-1,0)-np.roll(A[0],-1,1)-A[1]; B[0,0]+=2*pi*k     # curl: A0(x)+A1(x+e0)-A0(x+e1)-A1(x)
    M=0; g=np.zeros_like(p); gA=np.zeros_like(A)
    for m in (0,1):
        q=np.roll(p,-1,m); ph=np.exp(1j*A[m])[...,None]; D=p-ph*q
        M+=(abs(D)**2).sum(); g+=D; g-=np.roll(ph.conj()*D,1,m)
        gA[m]=2*np.real(np.conj(D)*(-1j*ph*q)).sum(-1)
    F=(B**2).sum()
    if parts: return M,F,A,p,B
    gp=2*g; gp=(gp-p*np.real(np.conj(p)*gp).sum(-1,keepdims=True))/nr
    G=np.empty_like(A); G[0]=B-np.roll(B,1,1); G[1]=np.roll(B,1,0)-B
    return a*M+kap*F, np.concatenate([(a*gA+kap*2*G).ravel(),(a*gp.real).ravel(),(a*gp.imag).ravel()])
# gradient check
L,N=4,2; x=rng.normal(size=2*L*L+2*L*L*N); f,g=en(x,L,N,1,.7,.3); d=rng.normal(size=x.size); h=1e-6
print("gradient check",(en(x+h*d,L,N,1,.7,.3)[0]-en(x-h*d,L,N,1,.7,.3)[0])/(2*h)-g@d)
best={}; t0=time.time(); viol=0; runs=0; minX=9; mind=9
for L in (4,6,8,12):
  for k in (1,2,3,L*L//4,L*L//2):
    for ratio in (.05,.3,1,3,10,60):       # a/kap
      for N in (1,2,4):
        for init in range(3 if L<=6 else 2):
          if time.time()-t0>420: continue
          A=np.zeros((2,L,L))
          if init==0: A=rng.normal(size=(2,L,L))*.1
          elif init==1:        # uniform field gauge
              b=2*pi*k/L**2; i=np.arange(L); A[1]=b*i[:,None]; A[0][-1,:]=-b*L*i; A[1]=A[1]; 
          else: A=rng.uniform(-pi,pi,(2,L,L))
          x=np.concatenate([A.ravel(),rng.normal(size=2*L*L*N)])
          s=minimize(en,x,args=(L,N,k,ratio,1.),jac=True,method='L-BFGS-B',options=dict(maxiter=1500,maxcor=15)); runs+=1
          M,F,A,p,B=en(s.x,L,N,k,ratio,1.,True)
          R=(ratio*M+F)*(1/(2*ratio)+1/(4*pi*pi))/k; Q=(sqrt(M/2)+sqrt(F)/(2*pi))/sqrt(k)
          if R<1-1e-9 or Q<1-1e-9: viol+=1
          key=(L,k); o=best.get(key,(9,)); 
          if min(R,Q)<o[0]: best[key]=(min(R,Q),R,Q,ratio,N,M,F)
          # plaquette by plaquette: holonomy inequality with own lift
          th=[];be=[]
          for m in (0,1):
              z=(np.conj(p)*np.exp(1j*A[m])[...,None]*np.roll(p,-1,m)).sum(-1)   # <psi_x, e^{iA}psi_y> = cos t + i v sin t
              t=np.arccos(np.clip(z.real,-1,1)); v=np.where(t>1e-9,z.imag/np.maximum(np.sin(t),1e-300),0); v=np.clip(v,-1,1); th.append(t); be.append(v*t)
          dd=[np.sqrt(np.maximum(t*t-bb*bb,0)) for t,bb in zip(th,be)]
          cur=be[0]+np.roll(be[1],-1,0)-np.roll(be[0],-1,1)-be[1]; ell=dd[0]+np.roll(dd[1],-1,0)+np.roll(dd[0],-1,1)+dd[1]
          X=B-cur; minX=min(minX,(ell**2+X**2-2*pi*abs(X)).min()); mind=min(mind,abs(X.sum()-2*pi*k)*-1)
          # wrong sign of beta: does the holonomy inequality then fail?
          Xw=B+cur; best['wrongsign']=(min(best.get('wrongsign',(9,))[0],(ell**2+Xw**2-2*pi*abs(Xw)).min()),)
print("runs",runs,"violations",viol,"time %.0f"%(time.time()-t0))
for key in best: print(key,tuple(round(float(u),4) for u in best[key]))
print("holonomy: min of ell^2+X^2-2pi|X| over plaquettes",minX," |sum X-2pi k| max",-mind)
# random fields and vectors (no minimisation): holonomy inequality under large random fluctuations
mn=9;mw=9
for _ in range(4000):
    N=int(rng.integers(1,5)); p=rng.normal(size=(4,N))+1j*rng.normal(size=(4,N)); 
    if rng.random()<.6: p=p[0]+p*rng.choice([.03,.1,.4,1])
    p/=np.sqrt((abs(p)**2).sum(-1,keepdims=True)); A=rng.uniform(-pi,pi,4)*rng.choice([.1,.3,1]); ell=0;c=0
    for i in range(4):
        z=np.vdot(p[i],np.exp(1j*A[i])*p[(i+1)%4]); t=np.arccos(np.clip(z.real,-1,1)); v=np.clip(z.imag/max(np.sin(t),1e-300),-1,1); c+=v*t; ell+=t*sqrt(max(0,1-v*v))
    for m in (-2,-1,0,1,2):
        X=A.sum()+2*pi*m-c; mn=min(mn,ell**2+X*X-2*pi*abs(X)); Xw=A.sum()+2*pi*m+c; mw=min(mw,ell**2+Xw*Xw-2*pi*abs(Xw))
print("random quadrilaterals: min",mn," with the wrong sign of beta (must be negative):",mw)
# duality: M(A) from psi; W_x=<psi_x,(D psi)_x>, W<=D ?
for L in (4,6):
    k=2; b=2*pi*k/L**2; i=np.arange(L); A=np.zeros((2,L,L)); A[1]=b*i[:,None]; A[0][-1,:]=-b*L*i; A+=rng.normal(size=A.shape)*.4; N=6
    bst=None
    for tr in range(6):
        f=lambda y: (lambda r:(r[0],r[1][2*L*L:]))(en(np.concatenate([A.ravel(),y]),L,N,k,1.,0.))
        s=minimize(f,rng.normal(size=2*L*L*N),jac=True,method='L-BFGS-B',options=dict(maxiter=20000,maxfun=40000,ftol=1e-15,gtol=1e-10))
        if bst is None or s.fun<bst.fun: bst=s
    M,F,_,p,B=en(np.concatenate([A.ravel(),bst.x]),L,N,k,1.,0.,True); V=L*L; Dm=np.zeros((V,V),complex); ix=np.arange(V).reshape(L,L)
    for m in (0,1):
        for x,y,aa in zip(ix.ravel(),np.roll(ix,-1,m).ravel(),A[m].ravel()): Dm[x,x]+=1;Dm[y,y]+=1;Dm[x,y]-=np.exp(1j*aa);Dm[y,x]-=np.exp(-1j*aa)
    P=p.reshape(V,N); W=np.real((np.conj(P)*(Dm@P)).sum(1)); print("duality L",L,"M",M,"sum W",W.sum(),"min W",W.min(),"min eig D-W",np.linalg.eigvalsh(Dm-np.diag(W))[0],"flux check",B.sum()/(2*pi))
print("RESULT geo maxrss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
