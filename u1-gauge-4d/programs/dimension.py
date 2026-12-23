#!/usr/bin/env python3
"""Control: why the argument needs four dimensions.  usage: dimension.py 4 | 3
The sum over translates of (m,h)^2 for a coclosed plane wave h of momentum k is |z(k)|^2/|kappa(k)|^2*|h|^2, z = Fourier transform of dm, |kappa|^2 = sum (2-2cos k_i).
In dimension 4 dm is a closed loop (here: a unit square) and the ratio stays bounded as k -> 0. In dimension 3 dm is a set of charges (here: one charge) and it does not."""
import sys; from math import cos,pi
D=int(sys.argv[1]); r=[]
for L in (16,32,64,128,256):
    k=2*pi/L; kap=2-2*cos(k)            # momentum along axis 1 (D=3), or along axis 1 with the square in the plane 12 (D=4)
    z2=1. if D==3 else 2-2*cos(k)       # D=4: two opposite links along axis 2 at distance 1: |1-e^{ik}|^2 ; the links along axis 1 cancel at k_2=0
    r.append(z2/kap); print('dimension %d, torus side %4d, smallest momentum: ratio %.4f'%(D,L,r[-1]))
if max(r)>1+1e-9: print('RESULT dimension: REFUSED: in dimension %d the ratio grows like L^2 (factor %.2f per doubling); monopoles are points, no bound uniform in k -> 0'%(D,r[-1]/r[-2])); sys.exit(1)
print('RESULT dimension: ACCEPTED: the ratio is bounded by 1 in dimension %d'%D)
