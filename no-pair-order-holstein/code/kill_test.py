# Tests that could refute the one-site lemma (floating point; not a proof; numpy; below 100 MB).
# The exact one-site weights are computed with the Mehler kernel on a grid: the loop measure of the oscillator is
# Tr prod K, with the potential exp(+-|A|/n) and with walls.  More time slices make the "bad" weight larger, the limit is the exact value.
import numpy as np, math, resource
def bound(u, th, m, G):
    y = np.linspace(-14*math.sqrt(u)-2*u, 14*math.sqrt(u)+2*u, 60001); dy = y[1]-y[0]
    B = np.exp(-2*np.maximum(np.abs(y)-G, 0)**2/(u*th*th)); f = np.exp(-(y+m)**2/(2*u))*(2+2*np.cosh(y))/math.sqrt(2*math.pi*u)
    Den = 2+2*math.exp(u/2)*math.cosh(m); r = math.sinh(th/2)/(th/2)
    return r*(f*B).sum()*dy/Den, r*f.sum()*dy/Den
def exact(u, th, m, G, n):
    s = math.sqrt(u*(th/2)/math.tanh(th/2)); L = 6.*s+u; N = max(420, int(2*L/(.75*th*math.sqrt(u/n)))); x = np.linspace(-L, L, N); dx = x[1]-x[0]   # x = phi
    e = th/n; v = u*th                                    # kernel of exp(-e*H), H = -(v th/2) d^2 + x^2/(2 u) (per unit time th)
    a = 1/(2*v)                                           # Mehler: mass*freq = 1/(u th)
    K = np.sqrt(a/(math.pi*math.sinh(e)))*np.exp(-a*((x[:, None]**2+x[None, :]**2)*math.cosh(e)-2*x[:, None]*x[None, :])/math.sinh(e))*dx
    Z0 = 1/(2*math.sinh(th/2)); A = x-m; out = [0., 0.]
    def tr(w): 
        S = np.sqrt(w); M = S[:, None]*K*S[None, :]; ev = np.linalg.eigvalsh(M); return (ev**n).sum()/Z0
    for c, wt in ((0, 2.), (1, 1.), (-1, 1.)):
        pot = np.exp(c*np.abs(A)/n); full = tr(pot)
        good = tr(pot*(A > G))+tr(pot*(A < -G)); out[0] += wt*(full-good); out[1] += wt*full
    Den = 2+2*math.exp(u/2)*math.cosh(m); return out[0]/Den, out[1]/Den, tr(np.ones(N))
bad = 0; cnt = 0; terr = 0; tight = 0; tp = 0
print("u  Omega/T  mu/T  g/U | bad weight, n=16, n=64 | bound | p, bound | trace check")
for u in (1., 3., 5., 8., 14.):
    for th in (.25, 1., 3.):
        if th*math.sqrt(u) < .45: continue
        for m in (0., .3*u):
            for ga in (.08, .17):
                q1, p1, t1 = exact(u, th, m, ga*u, 16); q, p, t = exact(u, th, m, ga*u, 64); bq, bp = bound(u, th, m, ga*u)
                cnt += 2; terr = max(terr, abs(t-1), abs(t1-1)); bad += (q > bq*(1+1e-6)) + (p > bp*(1+1e-6)); tight = max(tight, q/bq); tp = max(tp, p/bp)
                if ga == .17: print("%4.1f %.2f %.2f %.2f | %.4e %.4e | %.4e | %.5f %.5f | %.6f" % (u, th, m, ga, q1, q, bq, p, bp, t))
# closed form of the paper against direct integration, and the worst chemical potential
def Nb(z): return .5*math.erfc(z/math.sqrt(2))
mx = 0
for u in (.7, 4., 11.):
    for th in (.5, 1., 3.):
        for ga in (.1, .2):
            al = 4/th**2; AA = 1+al; r = math.sqrt(u)
            v = math.exp(-u/2)*(1-2*Nb(ga*r))+Nb((1-ga)*r)-Nb((1+ga)*r)
            for c, w in ((0, 2), (1, 1), (-1, 1)): v += w/math.sqrt(AA)*math.exp(-u*(.5+al*ga*ga/2-(al*ga+c)**2/(2*AA)))*Nb((ga-c)*math.sqrt(u/AA))
            q0 = v/(1+math.exp(-u/2)); b0 = bound(u, th, 0, ga*u)[0]/(math.sinh(th/2)/(th/2)); mx = max(mx, abs(q0/b0-1)); cnt += 1
            last = b0*(math.sinh(th/2)/(th/2))
            for m in (.1*u, .3*u, u): b = bound(u, th, m, ga*u)[0]; cnt += 1; bad += b > last*(1+1e-9); last = b
bad += mx > 1e-6
bad += terr > 1e-5                                         # the grid must reproduce the free trace, else the test says nothing
# mutant: loop hitting probability with exponent 12 instead of 2 must violate the bound
mut = 0
for u in (3., 8.):
    q = exact(u, 1., 0, .08*u, 64)[0]; y = np.linspace(-10*u-20, 10*u+20, 40001); dy = y[1]-y[0]
    B = np.exp(-12*np.maximum(np.abs(y)-.08*u, 0)**2/u); mut += q > 1.0422*(np.exp(-y*y/(2*u))*(1+np.cosh(y))*B).sum()*dy/math.sqrt(2*math.pi*u)/(1+math.exp(u/2))
print("RESULT kill_test: %s; checks %d, violations %d; largest exact/bound: bad weight %.3f, p %.4f; free trace reproduced to %.0e; closed form agrees to %.1e; mutant caught: %s; memory %.0f MB" % ("PASS" if not bad and mut else "FAIL", cnt, bad, tight, tp, terr, mx, bool(mut), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
