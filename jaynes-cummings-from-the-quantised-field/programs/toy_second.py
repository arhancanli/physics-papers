"""Second program, written separately from toy.py. Excited level with two states, random coupling matrices without any parity, list of basis states with at most three photons.
Tests Theorem 1 (exact splitting, second-order formula, dark state) and Theorem 2 (all detunings)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import itertools, numpy as np
E = [0., 1., 1., 1.55, 2.3, 3.1]; other = (0.63, 1.44); aa = (.3, .25, .35); rng = np.random.default_rng(7); M = []
for l in range(3): m = rng.normal(size=(6, 6)) + 1j*rng.normal(size=(6, 6)); M.append(.15*(m + m.conj().T))
I = rng.normal(size=(6, 6)); I = .3*(I + I.T); basis = [(s,) + n for s in range(6) for n in itertools.product(range(4), repeat=3) if sum(n) <= 3]; ix = {b: i for i, b in enumerate(basis)}
def field(l, b):
    n = b[1+l]; up = list(b); up[1+l] += 1; r = [(tuple(up), (n+1)**.5)]
    if n: dn = list(b); dn[1+l] -= 1; r.append((tuple(dn), n**.5))
    return r
def ham(g, wc):
    w = (wc,) + other; H = np.zeros((len(basis),)*2, complex)
    for b, i in ix.items():
        H[i, i] += E[b[0]] + sum(x*y for x, y in zip(b[1:], w))
        for s in range(6): H[ix[(s,) + b[1:]], i] += g*g*I[s, b[0]]
        for l in range(3):
            for b2, f in field(l, b):
                for s in range(6):
                    k = ix.get((s,) + b2[1:]); 
                    if k is not None: H[k, i] += g*M[l][s, b[0]]*f
                for l2 in range(3):
                    for b3, f3 in field(l2, b2):
                        if b3 in ix: H[ix[b3], i] += g*g*aa[l]*aa[l2]*f*f3
    return H
u = M[0][1:3, 0]; v = np.linalg.norm(u); eta = u/v; dark = np.array([-eta[1].conj(), eta[0].conj()])
def shift(wc):
    w = (wc,) + other; x = np.zeros(6, complex); x[1:3] = eta; Se = (x.conj()@I@x).real; Sg = 2*aa[0]**2 + I[0, 0]
    for l in range(3):
        y = M[l]@x; Se -= sum(abs(y[j])**2/(E[j] + w[l] - 1) for j in range(6) if (l, j) != (0, 0)); Sg -= (1 + (l == 0))*sum(abs(M[l][j, 0])**2/(E[j] + w[l]) for j in range(6))
    return Sg - sum(abs(M[0][j, 0])**2/(E[j] - wc) for j in (0, 3, 4, 5)) - Se
val = lambda n, x: print('VALUE second_%s %.8g' % (n, x)); val('v', v); T = np.concatenate([np.linspace(0, 40, 800), rng.uniform(0, 4e7, 1200)])
ie = [ix[(1, 0, 0, 0)], ix[(2, 0, 0, 0)]]; rows = [i for i, b in enumerate(basis) if b[0] in (1, 2)]
def prob(ev, U, vec, rw, t): p = np.zeros(len(basis), complex); p[ie] = vec; c = U.conj().T@p; return np.sum(abs((U[rw]*c)@np.exp(-1j*np.outer(ev, t)))**2, axis=0), c
for x0 in (0., .8):
    for g in (.04, .02, .01, .005):
        wc = 1 + x0*g*v; ev, U = np.linalg.eigh(ham(g, wc)); t = T/g; P, c = prob(ev, U, eta, rows, t); k = np.sort(np.argsort(-abs(c)**2)[:2]); om = ev[k[1]] - ev[k[0]]; A = 4*g*g*v*v; n = 'D%.1f_g%.3f' % (x0, g)
        for name, D in (('formula', wc - 1 + g*g*shift(wc)), ('no_shift', wc - 1)): val('%s_%s' % (name, n), abs(P - 1 + A/(D*D + A)*np.sin(om*t/2)**2).max()/g**2); val('splitting_%s_%s' % (name, n), (om - (D*D + A)**.5)/g**3)
        val('dark_' + n, (1 - prob(ev, U, dark, rows, t)[0]).max()/g**2)
for g in (.004, .002):                                        # between the two theorems: detuning 3 g, 10 g, 30 g
    for f in (3, 10, 30): ev, U = np.linalg.eigh(ham(g, 1 + f*g)); val('detuned_%d_g%.3f' % (f, g), (1 - prob(ev, U, eta, ie, T/g)[0]).max()*f*f)
print('memory %.0f MB' % rss(200)); print('RESULT done')
