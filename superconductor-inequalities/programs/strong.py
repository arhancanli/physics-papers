# Eliashberg theory for H_c2 of the cylinder: one phonon of energy 1, momentum-independent interaction lam, no Coulomb term. Lowest Landau level, exact there.
import numpy as np, sys
from scipy.special import erfcx
from scipy.optimize import brentq
from scipy.linalg import eigh
def top(T,s,lam):
    N=int(max(30,10/(2*np.pi*T))); n=np.arange(N); l=lam/(1+(2*np.pi*T*np.arange(2*N+1))**2); w=np.pi*T*(2*n+1)+np.pi*T*(l[0]+2*np.r_[0,np.cumsum(l[1:N])])
    K=1/w if s==0 else np.sqrt(2*np.pi)/s*erfcx(np.sqrt(2)*w/s); r=np.sqrt(np.pi*T*K); A=(l[abs(n[:,None]-n)]+l[n[:,None]+n+1])*r[:,None]*r
    return eigh(A,eigvals_only=True,subset_by_index=[N-1,N-1])[0]-1
for lam in (.6,.8,1.,1.5,2.,3.):
    Tc=brentq(lambda T:top(T,0,lam),.03*lam**2,.4*lam,xtol=1e-10); H=lambda t:brentq(lambda x:top(t*Tc,np.exp(x),lam),np.log(Tc)-6,np.log(Tc)+4,xtol=1e-11); f=lambda t:np.exp(2*H(t)); a,b=f(.985)/.015,f(.97)/.03
    print('lam %.1f Tc %.4f  H_c2/(T_c slope) at t = .05 .3 .6: '%(lam,Tc)+' '.join('%.4f'%(f(t)/(2*a-b)) for t in (.05,.3,.6)),flush=True)
print('weak coupling (curve.py):                       .5888 .5287 .3554')
