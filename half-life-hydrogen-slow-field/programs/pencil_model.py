# Finite-dimensional model of Sections 6 and 10 (floating point, no part of the proofs): one level with slope -1 in Z, 24 levels with slopes in [-1/4,0],
# weak random couplings, half of the cases in forced resonance. K_Z = K_0 - Z B; (K_Z + kappa Z) g = Q g.
# Test 1: for Im Q > 0 there is exactly one solution with Im Z < 0, and |v|^2 <= V_*, u >= 0. Test 2: a real level X with ground state share m >= m_0
# satisfies |Z(q + i eta) - X| <= C eta. --control uses all levels with a share between 0.05 and 0.4 instead: the bound must then fail.
import sys, numpy as np, scipy.linalg as sl
control='--control' in sys.argv; rng=np.random.default_rng(11); kap,m0=.4,.48; n=24; cnt=set(); worst=wV=0; wu=9; num=0
for tr in range(3000):
    b=np.r_[1,rng.uniform(0,.25,n)]; w=10**rng.uniform(-4,-1); d=np.r_[0,rng.uniform(-1,1,n)]; X=rng.uniform(-1,1)
    if tr%2: d[1]=-X*(1-b[1])+w*rng.normal()
    K=np.diag(d).astype(complex); c=w*(rng.normal(size=n)+1j*rng.normal(size=n)); K[0,1:]=c; K[1:,0]=c.conj()
    ev,U=np.linalg.eigh(K-X*np.diag(b)); m=abs(U[0])**2
    for j in np.where((m>.05)&(m<.4) if control else m>=m0)[0]:
        eta=1e-7*w; Q=ev[j]+kap*X+rng.uniform(-eta,eta)+1j*eta; Z,G=sl.eig(K-Q*np.eye(n+1),np.diag(b-kap)); k=np.where(Z.imag<0)[0]; cnt.add(len(k))
        z=Z[k[0]]; g=G[:,k[0]]/G[0,k[0]]; num+=1; worst=max(worst,abs(z-X)/eta); wV=max(wV,(abs(g[1:])**2).sum()); wu=min(wu,(-(1-kap)*z-Q).imag/eta)
good=cnt=={1} and wV<=1/(kap-.25) and wu>-1e-3 and worst<100
print('levels tested',num,'| number of solutions with Im Z < 0:',sorted(cnt),'| max |v|^2 = %.2f (V_* = %.2f) | min u/eta = %.1e | max |Z-X|/eta = %.3g'%(wV,1/(kap-.25),wu,worst))
print('RESULT pencil_model','PASSED' if good else 'FAILED'); sys.exit(not good)
