# Second program for the decay rates, written separately and with another method (finite differences and Crank-Nicolson steps instead of FFT splitting).
# Repeats the first three runs of logs/runs.log (one-level atom, F = 0.08) and compares. Floating point, no part of the proofs.
import numpy as np, re, sys, os
from scipy.linalg import solve_banded, eigh_tridiagonal
here=os.path.dirname(os.path.abspath(__file__)); L=[re.match(r'RESULT pot 1 F (\S+) Z \S+ gamma (\S+) E0 \S+ lossHC (\S+)',l) for l in open(here+'/logs/runs.log')]; L=[[float(q) for q in m.groups()] for m in L if m][:3]; bad=0
for F,gam,ref in L:
    w=gam*F; T=np.pi/w; box=2.5*F/w**2+80; dx=.1; n=int(box/dx); x=np.arange(-n,n+1)*dx; N=len(x); V=-1.125/np.cosh(x/.8)**2
    e,v=eigh_tridiagonal(V+1/dx**2,-np.ones(N-1)*.5/dx**2,select='i',select_range=(0,0)); p0=v[:,0]; psi=p0.astype(complex)
    ns=int(np.ceil(T/.03)); h=T/ns; ab=np.zeros((3,N),complex); ab[0,1:]=ab[2,:-1]=-.25j*h/dx**2; damp=-.35j*(4*np.maximum(abs(x)/box-.75,0))**2; t=-T/2; A=[0.]
    for j in range(70):
        for s in range(ns):
            env=np.sin(.5*np.pi*min((t+h/2+T/2)/(8*T),1))**2; H=V+1/dx**2+F*env*np.cos(w*(t+h/2))*x+damp   # force along -x: same rate by reflection
            r=(1-.5j*h*H)*psi; r[1:]+=.25j*h/dx**2*psi[:-1]; r[:-1]+=.25j*h/dx**2*psi[1:]; ab[1]=1+.5j*h*H; psi=solve_banded((1,1),ab,r,overwrite_b=True,check_finite=False); t+=h
        A.append(np.log(abs(p0@psi)**2))
    n0=8+62//3; rate=-(A[70]-A[n0])/(70-n0); bad+=abs(rate/ref-1)>.05
    print('F %.3f omega/F %.5f loss per half cycle: this program %.4e, log %.4e, ratio %.3f'%(F,gam,rate,ref,rate/ref),flush=True)
print('RESULT rate_check','FAILED' if bad else 'PASSED'); sys.exit(int(bad>0))
