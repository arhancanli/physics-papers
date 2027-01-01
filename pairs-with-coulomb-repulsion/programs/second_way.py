# A second, independent computation in floating point: trial energy, integral J, largest r, static energies of mirrored defects, other dimensions.
import numpy as np, itertools, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import check, finish
from math import pi, sqrt, erfc, exp
W3 = 1.5163860591519780                                   # Watson's integral of 1/(1-gamma), d = 3
# 1. product of cubes of 8 sites: real vector, mean field between the cubes
xs = list(itertools.product(range(2), repeat=3)); n = np.arange(256); occ = (n[:, None] >> np.arange(8)) & 1; rho = .5-occ
Hin = np.zeros((256, 256)); Cc = np.zeros(256); Xs = np.zeros((256, 256))
for i, j in itertools.combinations(range(8), 2):
    Cc += 1.3*rho[:, i]*rho[:, j]/math.dist(xs[i], xs[j])        # the vector is optimised at r = 1.3
    if sum(abs(a-b) for a, b in zip(xs[i], xs[j])) == 1:
        k = np.nonzero(occ[:, i] != occ[:, j])[0]; Hin[k ^ (1 << i) ^ (1 << j), k] -= 1
for i in range(8): Xs[n ^ (1 << i), n] += .5
m = .5
for _ in range(400):
    w, v = np.linalg.eigh(Hin+np.diag(Cc)-2*3*m*Xs); f = v[:, 0]; m = f@Xs@f/8
Ecube = f@Hin@f-2*12*m*m; c1 = -sum((f*f)@(rho[:, i]*rho[:, j])/math.dist(xs[i], xs[j]) for i, j in itertools.combinations(range(8), 2))
e0, e1 = -Ecube/8, c1/8; print("1. trial energy per site: e_T = %.6f + %.6f r ; mean charge at a site %.1e" % (e0, e1, abs((f*f)@rho).max()))
# 2. J by the trapezoid rule (the integrand k is smooth and periodic)
def J(lam, a, N=64):
    c = np.cos(2*pi*(np.arange(N)+.5)/N); g = (c[:, None, None]+c[None, :, None]+c[None, None, :])/3; h = lambda g: np.maximum(lam+(1-lam)*g, 0)**2/(1+a*g); h1 = 1/(1+a)
    return (h1*W3-((h1-h(g))/(1-g)).mean())/48
J0 = J(.5, .9); print("2. J(1/2, 9/10) = %.9f (N=64), %.9f (N=96); bound used in the claim 0.0108779: %s" % (J0, J(.5, .9, 96), J0 < .0108779))
# Madelung number of NaCl by Ewald
def ewald(places, q, P=2., eta=2.2):
    """energy per period cell P^3 of a neutral periodic set of charges"""
    im = np.array(list(itertools.product(range(-4, 5), repeat=3)))*P; g = np.array([k for k in itertools.product(range(-9, 10), repeat=3) if any(k)])*2*pi/P; g2 = (g**2).sum(1)
    rec = 2*pi/P**3*(np.exp(-g2/4/eta**2)/g2*abs(np.exp(1j*g@places.T)@q)**2).sum(); e = rec-eta/sqrt(pi)*(q@q)
    for i in range(len(q)):
        d = np.sqrt(((places[i]-places[:, None, :]+im[None])**2).sum(2)); d[d < 1e-9] = np.inf; e += .5*q[i]*(q[:, None]*np.vectorize(erfc)(eta*d)/d).sum()
    return e
stag = np.array([(-1.)**sum(x) for x in xs]); al = -2*ewald(np.array(xs, float), stag)/8; print("   Madelung number %.9f" % al)
def m2(r, lam=.5, a=.9, J_=None):
    eT = e0+e1*r; ep = al*r/8; return lam/4+(1-lam)*(eT-ep)/12-sqrt((eT+ep+a/2+a*r*eT/12)*(J_ or J(lam, a)))
lo, hi = 0, 4
for _ in range(50): mid = (lo+hi)/2; lo, hi = (mid, hi) if m2(mid, J_=J0) > 0 else (lo, mid)
print("   order bound m*^2: r=0 %.4f, 1 %.4f, 2 %.5f, 2.07 %.6f, 3 %.4f, 200 %.2f, r=-1 %.3f ; zero at r = %.4f" % (*[m2(r, J_=J0) for r in (0, 1, 2, 2.07, 3, 200)], m2(-1, J_=J0), lo))
best = max((next((r for r in np.arange(3.2, 1.8, -.005) if m2(r, l, a, j) > 0), 0), l, a) for l in np.arange(.3, .8, .05) for a in (.8, .85, .9, .93, .95, .97) for j in [J(l, a, 32)]); print("   best other weights: r = %.3f at lambda %.2f, a %.2f" % best)
# 3. static energies of a cell with a defect, mirrored in all directions: charges qv at v, qj at v +- e_j/3
E = np.eye(4); pl = np.array([np.array(x, float)+(0 if k == 0 else (-1.)**x[k-1]*np.eye(3)[k-1]/3) for x in xs for k in range(4)]); sg = np.repeat(stag, 4)
en = lambda q: ewald(pl, sg*np.tile(q, 8))/8
Mx = np.array([[en(E[i]+E[j])-en(E[i])-en(E[j]) if i != j else 2*en(E[i]) for j in range(4)] for i in range(4)]); ev = np.linalg.eigvalsh(Mx)
print("3. matrix of the static energy, eigenvalues", np.round(ev, 4), "; lowest energy per cell >= %.3f r sum Q^2, bound used: -3" % (ev[0]/2))
Q = [np.array((a, *b), float) for a in (-.5, .5, 1.5) for b in itertools.product((-1, 0, 1, 2, 3), repeat=3)]; dev = [(en_ := .5*q@Mx@q, q) for q in Q]
for r in (.5, 1., 2.07):
    U = 3.75*r+1.5; need = max(-r*e-U*(q[1:]@q[1:])-e0 for e, q in dev); print("   r = %.2f: with U = 3.75r+1.5 a bad cell needs J > %.3f (static sums) ; the theorem asks %.3f" % (r, need, 6.75*r))
i = min(range(len(dev)), key=lambda i: dev[i][0]+3*(Q[i]@Q[i])); print("   smallest slack W + 3 sum Q^2 = %.3f at charges" % (dev[i][0]+3*(Q[i]@Q[i])), Q[i])
# 4. one dimension and two: the sum in the order bound
for d, Ls in ((1, (10, 100, 1000, 10000)), (2, (16, 64, 256)), (3, (8, 16, 32, 64))):
    out = []
    for L in Ls:
        c = np.cos(2*pi*np.arange(L)/L); g = c if d == 1 else (c[:, None]+c)/2 if d == 2 else (c[:, None, None]+c[None, :, None]+c[None, None, :])/3; g = g.ravel()[1:]
        out.append(((.5+.5*g)**2/(8*2*d*(1-g)*(1+.9*g))).sum()/L**d)
    out1 = out if d == 1 else out1
    print("4. d = %d: M^-1 sum over p != 0 in the order bound, L = %s:" % (d, Ls), np.round(out, 5))
check("trial energy agrees with the exact program", abs(e0-1.527885) < 2e-5 and abs(e1-.058431) < 2e-5)
check("J(1/2, 9/10) <= 0.0108779", J0 < .0108779)
check("order up to r = 2.07", all(m2(r, J_=J0) > 0 for r in np.arange(0, 2.0701, .01)))
check("static energy of every mirrored defect >= -3 r sum Q^2", all(e+3*(q@q) >= 0 for e, q in dev))
check("static energy >= -3/2 r sum Q^2", all(e+1.5*(q@q) >= 0 for e, q in dev) is False, True)
check("bounded sum in the order bound for a chain (d = 1)", out1[-1] > 50, True)
check("order bound positive for a chain with 100 sites", .125+.5*(e0-al/8)/12-sqrt(.53*(e0+.45)) < 0, True)
finish()
