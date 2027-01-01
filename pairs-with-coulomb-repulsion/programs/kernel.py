# V(z) for the force exp(-mu r)/r with all periodic images, by Ewald's method.
import numpy as np, itertools, math
from math import erfc, exp, sqrt, pi
def kernel(S, mu, eta=1.1, R=5, G=5):
    """V(z) = sum over images n, z+nS != 0, of exp(-mu|z+nS|)/|z+nS| for a real place z (Ewald split of the Yukawa force)."""
    S = np.array(S, float); vol = S.prod(); nr = [int(math.ceil(R*1.3/s))+1 for s in S]
    im = np.array(list(itertools.product(*[range(-k, k+1) for k in nr])))*S
    gr = [int(math.ceil(2*eta*G*s/(2*pi)))+1 for s in S]
    g = np.array(list(itertools.product(*[range(-k, k+1) for k in gr])))*2*pi/S
    g2 = (g**2).sum(1); wt = 4*pi/vol*np.exp(-(g2+mu*mu)/(4*eta*eta))/(g2+mu*mu); a = mu/(2*eta); memo = {}
    def V(z):
        z = np.array(z, float); z = z-S*np.round(z/S); key = tuple(np.round(np.abs(z), 9))
        if key in memo: return memo[key]
        s = float((wt*np.cos(g@z)).sum())
        for d in np.sqrt(((im+z)**2).sum(1)):
            if d < 1e-9: s += mu*erfc(a)-2*eta/sqrt(pi)*exp(-a*a)
            elif d < R*1.3: s += (exp(-mu*d)*erfc(eta*d-a)+exp(mu*d)*erfc(eta*d+a))/(2*d)
        memo[key] = s; return s
    return V
