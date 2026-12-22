"""The integrals I, K and the zero tau_0 of the function F in (2.7), in floating point (midpoint rule, extrapolated).
The proof uses only the bounds I <= 0.3991, K <= 0.6614 proved by hand in Lemma 2.2."""
import sys
import numpy as np


def averages(m):
    x = np.cos((np.arange(m)+.5)*np.pi/m)
    h = x[:, None]+x[None, :]
    I = K = 0.
    for z in x:
        g = np.maximum((h+z)/3, 0)
        I += np.sum(g*np.sqrt((1+g)/(1-g)))
        K += np.sum(g/(1-g))
    return np.array([I, K])/m**3


a, b = averages(100), averages(200)
I, K = 2*b-a
print(f'I={I:.4f} K={K:.4f}  (by hand: I<=0.3991, K<=0.6614)')
ok = I < .3991 and K < .6614


def F(tau, D, I, K):
    r = (.25-np.log(2)/3*tau)/(2+D)
    return r-.5*np.sqrt((1+D)*r)*I-tau*K/6


def zero(D, I, K):
    lo, hi = 0., .5
    for _ in range(60):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if F(mid, D, I, K) > 0 else (lo, mid)
    return lo


for D in (7/12, .8, 1.):
    print(f'Delta={D:.4f}  F(0)={F(0, D, I, K):.4f} tau_0={zero(D, I, K):.4f}   with the bounds by hand: F(0)={F(0, D, .3991, .6614):.4f} tau_0={zero(D, .3991, .6614):.4f}')
    ok = ok and F(0, D, .3991, .6614) > 0
print(f'RESULT constants: the bounds by hand hold and F(0)>0 up to Delta=1; failures {int(not ok)}')
sys.exit(int(not ok))
