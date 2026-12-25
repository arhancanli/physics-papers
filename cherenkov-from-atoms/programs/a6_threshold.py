# exact threshold along the axis: Bloch index n_ax(w) of light along z against n; and the lattice windows of slow charges (floating point)
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi
from crystal import Crystal
import bound
from a3_bound_check import Dex
cr=Crystal(.2,14); b=np.array([.3,.1])
for n in (1.33,1.5):
    ainv=4*pi/3+4*pi/(n*n-1)
    for w in (.1,.05):
        lo,hi=w*1.0001,w*3                                  # K along z: transversal eigenvalue of N
        g=lambda k: np.linalg.eigvalsh(ainv*np.eye(3)-cr.M(np.array([1e-9,0,k]),w))[0]
        for _ in range(50):
            m=(lo+hi)/2
            if g(m)>0: hi=m
            else: lo=m
        nax=lo/w; vc=1/nax; eta=bound.consts(w,n,.2)['eta']
        out=[]
        for x in (-1e-3,-1e-5,1e-5,1e-3,1e-2): v=vc*(1+x); out.append(f'{x:+.0e}: {Dex(cr,ainv,w,v,b,4)[0]:.3e} (FT {max(0,1-1/(n*v)**2):.2e})')
        print(f'n={n} w={w}: axis index {nax:.6f}, |n_ax^2-n^2|={abs(nax**2-n*n):.2e} <= eta={eta:.2e}; D at v=vc(1+x):',' '.join(out),flush=True)
print('MB',round(guard.mem()))
