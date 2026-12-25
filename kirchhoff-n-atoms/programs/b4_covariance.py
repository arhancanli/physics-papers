"""Program B4.  Lemma 4.1 on 300 random positive forms without time reversal: series for the thermal covariance V(H) against the closed form, invariance under the flow,
and the two inequalities V(H) <= K V(H0), V(H0) <= K V(H).
b4_covariance.py control   uses K = 1, which is wrong; the test must then fail (exit code 1)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import numpy as np, scipy.linalg as sl
rng=np.random.default_rng(1); n=4; s=np.block([[np.zeros((n,n)),np.eye(n)],[-np.eye(n),np.zeros((n,n))]]); T=0.4; worst=9; ferr=0; inv=0
def V(H):       # symmetric covariance of the thermal state of <z,Hz>/2, z' = s H z: V = (1/2) coth(i s H/(2T)) i s
    M=1j*s@H; e,U=np.linalg.eig(M); return ((U*(1/np.tanh(e/(2*T))))@np.linalg.inv(U)@(1j*s)/2).real
def VM(H,m=40000):
    si=np.linalg.inv(s); Hi=np.linalg.inv(H); B=si.T@Hi@si; k=2*np.pi*T*np.arange(1,m+1)
    e,U=sl.eigh(H,B); G=U@np.diag((1/(e[None,:]+k[:,None]**2)).sum(0)+1/(2*np.pi*T)**2/m)@U.T; return T*(Hi+2*G)
for _ in range(300):
    A=rng.normal(size=(2*n,2*n)); H0=A@A.T+.05*np.eye(2*n); M=np.eye(2*n)+.6*rng.normal(size=(2*n,2*n)); R=sl.sqrtm(H0).real; H=R@M.T@M@R
    sv=np.linalg.svd(M,compute_uv=0); kap=1 if 'control' in sys.argv else max(sv[0]**2,1/sv[-1]**2); a,b=V(H),V(H0); worst=min(worst,np.linalg.eigvalsh(kap*b-a)[0]/np.trace(b),np.linalg.eigvalsh(kap*a-b)[0]/np.trace(a))
    if _<20: ferr=max(ferr,np.abs(VM(H)-a).max()/np.abs(a).max()); F=sl.expm(s@H*0.7); inv=max(inv,np.abs(F@a@F.T-a).max()/np.abs(a).max())
print('series against closed form %.1e, invariance %.1e, smallest eigenvalue of kap V(H0)-V(H) and kap V(H)-V(H0) over trace %.2e (must be >= 0)'%(ferr,inv,worst))
if worst<0 or ferr>1e-7 or inv>1e-10: sys.exit('FAILED')
print('RESULT done')
