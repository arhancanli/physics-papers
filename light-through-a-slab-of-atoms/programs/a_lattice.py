# The lattice sums v_d by direct summation of retarded point dipoles in space (complex frequency), and the constants V_d of Lemma 4.1 in floating point.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from guard import guard, mem
guard(); worst=0.
def S_direct(k,q,d,eps,N):
    n=np.arange(-N,N+1,dtype=float); out=0j
    for i in range(0,len(n),40):
        X,Y=np.meshgrid(n[i:i+40],n,indexing='ij'); R2=X*X+Y*Y+d*d
        if d==0: R2=np.where(R2==0,np.inf,R2)
        R=np.sqrt(R2); K=k+1j*eps
        ph=np.where(np.isinf(R),0,np.exp(1j*K*np.where(np.isinf(R),0,R)))
        Yh=Y/R
        # E_y of dipole y: e^{ikR}[k^2(1-Yh^2)/R + (3Yh^2-1)(1/R^3 - ik/R^2)]
        out+=np.sum(ph*np.exp(1j*q*X)*(K*K*(1-Yh**2)/R+(3*Yh**2-1)*(1/R**3-1j*K/R2)))
    return out
def S_four(k,q,d,eps):
    n=np.arange(-8,9)*2*np.pi; X,Y=np.meshgrid(n,n); P2=(X+q)**2+Y**2; K=k+1j*eps
    s=np.sqrt(P2-K*K+0j); s=np.where(s.real<0,-s,s); s=np.where((X==0)&(Y==0),-1j*np.sqrt(K*K-q*q+0j),s)
    return 2*np.pi*np.sum((K*K-Y**2)/s*np.exp(-s*d))
for k,q in ((0.3,0.0),(0.3,0.15)):
    for d in (1,2):
        a=S_direct(k,q,d,0.03,900); b=S_four(k,q,d,0.03); worst=max(worst,abs(a-b)); print('k',k,'q',q,'d',d,'direct',np.round(a,6),'fourier',np.round(b,6),'diff %.1e'%abs(a-b))
    a=S_direct(k,q,0,0.03,900); print('   in-plane direct',np.round(a,5),'minus i(2/3)k^3 self, G=0 part',np.round(2j*np.pi*k*k/np.sqrt(k*k-q*q),5))
s=S_direct(1e-9,0,0,0,900); print('static in-plane %.5f'%s.real,'(+tail 2pi*0.5/900=%.5f)'%(np.pi/900))
# constants V_d: upper bounds for |q|<=k<=0.1
k=0.1; n=np.arange(-8,9)*2*np.pi; X,Y=np.meshgrid(n,n); m=(X!=0)|(Y!=0); X,Y=X[m],Y[m]
s=np.sqrt(X**2+Y**2-2*k*np.abs(X)-k*k); w=np.maximum(k*k,Y**2)
V=[2*np.pi*np.sum(w/s*np.exp(-s*d)) for d in range(1,12)]
print('V1 %.6f V2 %.3e V3 %.3e'%tuple(V[:3]),'sum V %.6f'%sum(V),'V*=sum(2^d-1)V %.6f'%sum((2**(i+1)-1)*v for i,v in enumerate(V)),'V**=sum(2^d+2^-d)V %.6f'%sum((2**(i+1)+2.0**-(i+1))*v for i,v in enumerate(V)),'sum d^2 V %.6f'%sum((i+1)**2*v for i,v in enumerate(V)))
print('RESULT %s, mem %.0f MB'%('ok' if worst<1e-8 and V[0]<0.16521 else 'BAD',mem()))
