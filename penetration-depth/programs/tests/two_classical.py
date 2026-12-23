# U = 0 (classical phases): the lattice London solution with vacuum layers, full nonlinear minimisation over all fields, an example where the depth is not monotone. below 150 MB
import numpy as np, resource, sys, time
from scipy.optimize import minimize
rng=np.random.default_rng(5); pi=np.pi; kap=4/pi**2
def lamN(s,N):
    q=1+s/2-np.sqrt(s+s*s/4); return q*(1-q**(N-1))/((1-q)*(1+q**N))
lam=lambda s:(np.sqrt(1+4/s)-1)/2
print("START",time.ctime())
# --- 1 quadratic problem WITH vacuum layers, G_H minimised directly; flux inside against lam_N
bad=0
for s in (0.01,0.3,1,5):
  for N in (4,9,40):
    v=3; n=N+2*v; a_in=np.zeros(n); a_in[v:v+N]=1          # J=s, g=1
    D=np.diff(np.eye(n),axis=0); M=D.T@D+np.diag(s*a_in)
    a=np.linalg.solve(M,D.T@np.ones(n-1)); b=D@a; Phi=b[v:v+N-1].sum()
    bad+=abs(Phi/2-lamN(s,N))>1e-9 or np.abs(b[:v]-1).max()>1e-9
print("RESULT London with vacuum: flux/2H = lam_N, B=H outside: failures",bad)
# --- 2 full nonlinear minimisation, d=2, unitary gauge theta=0: P=max H Phi/g2 - J sum(1-cos A) - sum B'^2/2g2 (A' on S only, B'=0 outside is optimal for a slab of d=2)
def solve(N,L,s,H,starts):
    def f(x):
        a1=x[:(N-1)*L].reshape(N-1,L); a2=x[(N-1)*L:].reshape(N,L)
        B=a2[1:]-a2[:-1]-(np.roll(a1,-1,1)-a1)
        val=(s*(1-np.cos(a1)).sum()+s*(1-np.cos(a2)).sum()+.5*(B**2).sum()-H*B.sum())
        w=B-H; g1=s*np.sin(a1)-(np.roll(w,1,1)-w); g2=s*np.sin(a2); g2[1:]+=w; g2[:-1]-=w
        return val,np.concatenate([g1.ravel(),g2.ravel()])
    best=None
    for k in range(starts):
        n=(N-1)*L+N*L; x0=rng.normal(size=n)*[0.01,1,3,6][k%4]
        if k%8==4: x0=np.concatenate([np.zeros((N-1)*L),np.repeat(H*(np.arange(N)-(N-1)/2),L)])+.05*rng.normal(size=n)
        r=minimize(f,x0,jac=True,method='L-BFGS-B',options=dict(maxiter=4000,ftol=1e-15,gtol=1e-9))
        if best is None or r.fun<best[0]: 
            a2=r.x[(N-1)*L:].reshape(N,L);a1=r.x[:(N-1)*L].reshape(N-1,L);B=a2[1:]-a2[:-1]-(np.roll(a1,-1,1)-a1)
            best=(r.fun,B.sum(),(B**2).sum(),np.abs(B-B.mean(1,keepdims=True)).max())
    return best
viol=0; mx=0;mn=9
for s in (0.3,1,6):
  H0=1/(1/pi+2*pi/s)
  for N,L in ((6,6),(10,8)):
    P={}
    for h in (.1,.45,.9,2.,6.):
      H=h*H0; e,Phi,B2,asym=solve(N,L,s,H,12); LAM=-e/(L*H*H); la=Phi/(2*L*H); P[h]=LAM
      lo=lamN(s,N); up=lamN(kap*s,N)/(1-h) if h<1 else np.inf
      ok=lo-1e-7<=LAM<=up+1e-7
      if h<.5:
        lp=lamN(kap*s,N)/(1-2*h); v=np.sqrt(1-lo/lp); ok&=lp*(1-v)-1e-7<=la<=lp*(1+v)+1e-7
      ok&= B2<=2*L*H*H*(2*la-lo)*(1+1e-7)
      if h<1: mx=max(mx,LAM/up); mn=min(mn,LAM/lo); viol+=not ok
      print("U=0 s=%g N=%d L=%d H/H0=%g: LAM %.4f lambda %.4f in [%.4f,%.4f] ok=%s asym %.1e (full penetration %.2f)"%(s,N,L,h,LAM,la,lo,up,ok,asym,(N-1)/2))
print("RESULT U=0 nonlinear violations",viol,"largest LAM/upper %.3f smallest LAM/lower %.6f"%(mx,mn))
# --- 3 the mean depth is not monotone in H: H=2pi against 3pi
for s in (1,6):
  r=[(-solve(4,4,s,H,24)[0])/(4*H*H) for H in (pi,2*pi,2.5*pi,3*pi,4*pi)]
  print("RESULT not monotone: g2J=%g N=L=4 mean depth at H/pi=1,2,2.5,3,4:"%s,[round(float(x),4) for x in r],"largest possible",1.5)
# --- 4 layer sum of cubes of the dipole kernel, 96^3 torus
from numpy.fft import fftn,ifftn
n=96; k=2*pi*np.fft.fftfreq(n); c=2-2*np.cos(k); e=c[:,None,None]+c[None,:,None]+c[None,None,:]; e[0,0,0]=1
G=ifftn(c[None,:,None]/e).real; S=(G**3).sum((1,2)); m=np.array([2,3,4,6,8,12,16])
print("POWER layer sums",["%.2e"%S[i] for i in m],"local powers",[round(float(x),2) for x in np.log(S[m[1:]]/S[m[:-1]])/np.log(m[1:]/m[:-1])])
# --- 5 control: no Josephson coupling: the field enters completely and passes every fixed bound as N grows
r=[(N,lamN(1e-12,N)) for N in (4,9,40)]; print("CONTROL J=0: depth at N=4,9,40:",[round(float(x),3) for _,x in r],"= (N-1)/2; upper bound at g2J=1, U=0, H->0 for every N: %.3f"%lam(kap))
print("END",time.ctime(),"mem MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(10**6 if sys.platform=='darwin' else 10**3))
