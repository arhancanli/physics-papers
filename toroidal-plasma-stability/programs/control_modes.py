# Floating point: control for the mode program: shape A with lower F0 (q0 below 1), n=1, radial grid packed around the surface q=1; must find negative energy where the
# Mercier number at that surface is clearly negative. Then larger n for the certified equilibria.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sys, resource
from equilibrium import Eq
from modes_test import assemble, modes, theta_map, pd, lowest
for F2 in (12.0,9.8,9.4,8.8,7.9):
    e=Eq('A',F2=F2); qe=theta_map(e,1.0)[1]; lo,hi=1e-3,1.0
    if e.q0<1<qe:
        for _ in range(40): m=(lo+hi)/2; lo,hi=(m,hi) if theta_map(e,m)[1]<1 else (lo,m)
        sr=lo; g=np.geomspace(2e-4,1,26); nd=np.unique(np.concatenate([[0,1,sr],sr-sr*g,sr+(1-sr)*g]))
    else: sr=float('nan'); nd=np.linspace(0,1,53)
    A,B,_=assemble(e,1,len(nd)-1,modes(1,e.q0,qe,6),nd=nd); lm=lowest(A,B)
    print('A shape, F0^2=%.1f q0=%.3f q edge %.3f, q=1 at s=%.3f, n=1: energy %s'%(F2,e.q0,qe,sr,'NEGATIVE' if lm is None else 'positive, min 2dW/int X^2=%.3f'%lm)); sys.stdout.flush()
for n,ex in ((10,8),(20,8)):
    for s in 'ABC':
        e=Eq(s); qe=theta_map(e,1.)[1]; ms=modes(n,e.q0,qe,ex)
        if n==20 and s!='A': continue
        A,B,_=assemble(e,n,40,ms,Nth=192); lm=lowest(A,B); print(s,'certified F0, n=%d, m=%d..%d: min 2dW/int X^2'%(n,ms[0],ms[-1]),lm); sys.stdout.flush()
print('RESULT control_modes done, rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
