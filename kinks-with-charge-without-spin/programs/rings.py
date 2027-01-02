"""Rings of the Toda-Peierls chain: the energy is minimised over ALL bond lengths, from random starts. No kink is put in by hand.
The limits (2 E_k, 2 E_pol, E_pol, E_k) are taken from identity.py only for comparison. Needs numpy and scipy. Floating point: a test, not a proof."""
import os, sys, resource
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from identity import Par
bad = 0
def check(name, val, ok, control=False):
    global bad
    bad += not ok; print(f"{name:88s} {val}  {'ok' if ok else 'WRONG'}{' (control)' if control else ''}", flush=True)
def levels(x, s):
    L = len(x); H = np.zeros((L, L)); i = np.arange(L-1); H[i, i+1] = -x[:-1]; H[i+1, i] = -x[:-1]; H[L-1, 0] += -s*x[-1]; H[0, L-1] += -s*x[-1]
    return np.linalg.eigh(H)
def toda(ka, P): return (lambda x: np.sum(ka*x*x-P*np.log(x))), (lambda x: 2*ka*x-P/x)
def energy(q, W, dW, s, nu, nd):
    """q = log x = bond length up to sign and scale; nu, nd electrons of spin up, down in the lowest levels"""
    x = np.exp(q); e, U = levels(x, s); f = np.zeros(len(x)); f[:nu] += 1; f[:nd] += 1
    R = (U*f)*1. ; r = np.sum(R*np.roll(U, -1, 0), 1); r[-1] *= s
    return W(x)+e@f, x*(dW(x)-2*r)
def relax(L, s, nu, nd, W, dW, starts):
    out = []
    for q0 in starts:
        r = minimize(energy, q0, (W, dW, s, nu, nd), jac=True, method="L-BFGS-B", options=dict(maxiter=6000, maxfun=9000, ftol=1e-16, gtol=1e-9, maxcor=30)); out.append((r.fun, r.x))
    out.sort(key=lambda t: t[0]); return out
def density(x, s, nu, nd):
    U = levels(x, s)[1]; return np.sum(U[:, :nu]**2, 1), np.sum(U[:, :nd]**2, 1)
def centre(w, j): z = np.sum(w*np.exp(2j*np.pi*j/L)); return (np.angle(z)*L/2/np.pi) % L
def closest(p, x, first, pos, half):
    """sup distance, on the bonds within 'half' of pos, to the explicit kink A -> B (bonds j = first, first+1, ... stand for 1, 2, ...)"""
    lam = np.log(p.X/p.Y); L = len(x); js = np.arange(int(np.ceil(pos-half)), int(pos+half)+1); k = js-first+1       # bond number in the formula
    lc = lambda q: np.logaddexp(q*lam, -q*lam); ev = k % 2 == 0; i = np.where(ev, k//2, (k+1)//2)
    def f(xi): return np.max(abs(x[(js-1) % L]-np.sqrt(p.b*np.exp(np.where(ev, lc(i+1-xi), lc(i-1-xi))-lc(i-xi)))))
    c0 = (pos-first+1)/2; g = np.linspace(c0-2, c0+2, 161); xi = g[np.argmin([f(t) for t in g])]
    return minimize(lambda t: f(t[0]), [xi], method="Nelder-Mead", options=dict(xatol=1e-10, fatol=1e-13)).fun
rng = np.random.default_rng(7)
for al, sizes in ((.6, (20, 30, 40)), (.3, (20, 40, 60))):
    p = Par(al, 1.); W, dW = toda(p.kappa, p.P); ek, ep = p.Ek(), p.Epol()[0]; es = p.estar(); print(f"--- al {al} be 1: E_k {ek:.6f} E_pol {ep:.6f}")
    for L in sizes:
        n = L//2; st = [np.log(p.X*p.Y)/2+rng.normal(0, .35, L) for _ in range(5)]; last = L == sizes[-1]; tol = 2e-3 if last else 1
        for s in (1, -1) if L == sizes[0] else (1 if n % 2 else -1,):
            e0 = relax(L, s, n, n, W, dW, st)[0][0]; res = relax(L, s, n-1, n-1, W, dW, st); e2, q = res[0]; x = np.exp(q); nu, nd = density(x, s, n-1, n-1); c = 1-nu-nd; j = np.arange(1, L+1)
            m = np.sort(abs(levels(x, s)[0]))[::2]; po, pe = centre(c*(j % 2), j), centre(c*(j % 2 == 0), j); dist = min((po-pe) % L, (pe-po) % L)
            near = np.minimum((j-po) % L, (po-j) % L) <= L/4
            sup = max(closest(p, x, 1, po, dist/2), closest(p, x, 2, pe, dist/2))
            check(f"L {L} sign {s:+d}: half filling - L e_*", f"{e0-L*es:+.1e}", abs(e0-L*es) < 10*tol)
            check(f"   two electrons out, spin 0: energy - 2E_k; starts within 1e-4", f"{e2-e0-2*ek:+.1e}; {sum(r[0]-e2 < 1e-4 for r in res)} of {len(res)}", abs(e2-e0-2*ek) < tol)
            check(f"   distance of the two centres; sup distance to two explicit kinks; levels/al", f"{dist:.2f}; {sup:.1e}; {m[0]/al:.1e}, {m[1]/al:.4f}", abs(dist-n) < 1.5 and (not last or sup < 5e-3))
            check(f"   missing charge: odd sites, even sites, at one kink; largest spin density", f"{c[::2].sum():.9f} {c[1::2].sum():.9f} {c[near].sum():.5f} {abs(nu-nd).max():.0e}", abs(c[::2].sum()-1) < 1e-9 and abs(c[1::2].sum()-1) < 1e-9 and (not last or abs(c[near].sum()-1) < 1e-2))
        r1 = relax(L, s, n, n-2, W, dW, st)[0][0]-e0; check("   spin 1: energy - 2E_pol", f"{r1-2*ep:+.1e}", abs(r1-2*ep) < 5*tol)
        r1 = relax(L, s, n, n-1, W, dW, st)[0][0]-e0; check("   one electron out: energy - E_pol", f"{r1-ep:+.1e}", abs(r1-ep) < tol)
        if last:
            r3 = relax(L, s, n-1, n-2, W, dW, st)[0][0]-e0; check("   CONTROL three electrons out: energy - 3E_k (only kinks) must not be 0; - (2E_k+E_pol)", f"{r3-3*ek:+.4f}; {r3-2*ek-ep:+.1e}", r3-3*ek > .05*al and abs(r3-2*ek-ep) < 2e-2, True)
            r4, q4 = relax(L, s, n-2, n-2, W, dW, st)[0]; a, b = density(np.exp(q4), s, n-2, n-2); check("   four electrons out: energy - 4E_k; missing charge odd, even", f"{r4-e0-4*ek:+.1e}; {(1-a-b)[::2].sum():.9f} {(1-a-b)[1::2].sum():.9f}", abs(r4-e0-4*ek) < (1e-2 if al < .5 else 1e-3))
            u = density(x, s, n-1, 0)[0]; check("   CONTROL spinless electrons, springs halved: charge at one kink must not be 1", f"{(.5-u)[near].sum():.5f}", abs((.5-u)[near].sum()-.5) < 1e-2, True)
            check("   CONTROL continuum value 2al/pi for E_k must be off", f"{(e2-e0)/2-2*al/np.pi:+.1e}", abs((e2-e0)/2-2*al/np.pi) > 5*abs((e2-e0)/2-ek), True)
    L = sizes[1]+1; n = L//2
    for nu, nd in ((n, n), (n+1, n), (n+1, n+1)):
        st = [np.log(p.X*p.Y)/2+rng.normal(0, .35, L) for _ in range(5)]; e, q = relax(L, 1, nu, nd, W, dW, st)[0]; a, b = density(np.exp(q), 1, nu, nd)
        check(f"odd ring L {L}, N = L{nu+nd-L:+d}: energy - L e_* - E_k; charge; spin; largest |spin density|", f"{e-L*es-ek:+.1e}; {L-nu-nd:+d}; {(nu-nd)/2}; {abs(a-b).max():.3f}", abs(e-L*es-ek) < 2e-3)
print("--- other springs, every even number N of electrons, N not L (Theorem 2): smallest distance of the last filled from the first empty level; largest spin density; L even: error of the missing charge")
springs = {"harmonic (x-1/2)^2": (lambda x: np.sum((x-.5)**2), lambda x: 2*(x-.5)), "x^4 + 1/x": (lambda x: np.sum(x**4+1/x), lambda x: 4*x**3-1/x**2), "2x^2 - sin(3x)/5 - log(x)/9": (lambda x: np.sum(2*x*x-np.sin(3*x)/5-np.log(x)/9), lambda x: 4*x-.6*np.cos(3*x)-1/(9*x))}
for name, (W, dW) in springs.items():
    gap = []; err = []; spin = []; small = []
    for L in (6, 7, 8, 10, 11, 14):
        for s in (1, -1):
            for h in range(1, L):
                if h == L/2: continue
                r = relax(L, s, h, h, W, dW, [rng.normal(-.3, .3, L) for _ in range(3)])[0][1]; e = levels(np.exp(r), s)[0]; a, b = density(np.exp(r), s, h, h)
                if np.exp(r).min() < 1e-4: small.append((L, s, 2*h)); continue      # a hopping of the minimiser vanishes: outside the theorem
                gap.append(e[h]-e[h-1]); spin.append(abs(a-b).max())
                if L % 2 == 0: err.append(max(abs((1-a-b)[k::2].sum()-(L/2-h)) for k in (0, 1)))
    check(f"{name}: {len(gap)} cases, {len(small)} with a vanishing hopping left out", f"{min(gap):.4f}; {max(spin):.0e}; {max(err):.0e}", min(gap) > 1e-5 and max(err) < 1e-7)
e = levels(np.ones(10), 1)[0]; check("CONTROL equal bonds, L 10: last filled and first empty level coincide (not a minimiser)", f"{e[4]-e[3]:.1e}", abs(e[4]-e[3]) < 1e-12, True)
e = [-2*np.sum(levels(t*np.ones(10), 1)[0][5:]) for t in (1, 10, 100)]; check("CONTROL no springs: energy falls without bound when all hoppings grow", " ".join(f"{t:.1f}" for t in e), e[2] < 9*e[1] < 81*e[0], True)
print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("rings.py:", "ALL OK" if not bad else f"{bad} WRONG"); sys.exit(bool(bad))
