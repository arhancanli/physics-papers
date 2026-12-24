# Islands with hopping -(1/V) S^+S^- between all pairs of sites (a solvable variant, no sound waves), up to V = 100000 sites.
# Written separately from small_islands.py.  Double precision.  Three kinds of tunnelling:
#   (U) uniform, Proposition 2.6: W = V^-2 (sum S^+_A)(sum S^-_B); only the space of largest spin is needed.
#   (B) bond by bond through m = V^(2/3) sites: W = (1/m) sum S^+_{A,x}S^-_{B,x}.  H commutes with the permutations of these m bonds:
#       symmetric space of m four-level systems (00, 10, 01, 11), occupation numbers (m-i-j-k, i, j, k); the other V-m sites of an island are one spin.
#   (P) W = m^-2 (sum S^+_A)(sum S^-_B) over the m contact sites: larger V possible.  Basis |n; a, a'>: a, a' particles on the contact sites.
# (B) and (P) are not covered by a statement of the paper; they test how the theorem on a contact works when V and m grow.
# "line": mean of the levels within 20 per cent of the first line of the rotor, "weight": their total weight.
# usage: python3 -I large_islands.py            tests, last line RESULT PASS
#        python3 -I large_islands.py control    false variants, last line RESULT CONTROLS REFUTED
import sys
from math import lgamma
import numpy as np
BAD = []
def need(ok, text):
    if not ok: BAD.append(text); print('BAD', text)
def rotor(E4, ng, EJ, K=30):
    j = np.arange(-K, K+1); e, v = np.linalg.eigh(np.diag(E4*(j-ng)**2.)-EJ/2*(np.eye(2*K+1, k=1)+np.eye(2*K+1, k=-1)))
    return e, (v.T@(j*v[:, 0]))**2, v[:, 0]*np.sign(v[K, 0]), j
def tri(al, be): return np.linalg.eigh(np.diag(al)+np.diag(be[:-1], 1)+np.diag(be[:-1], -1))
def lanczos(op, v, k):
    v = v/np.linalg.norm(v); al = []; be = []; p = np.zeros_like(v); b = 0.
    for i in range(k):
        w = op(v)-b*p; a = np.vdot(v, w); w -= a*v; al.append(a); b = np.linalg.norm(w); be.append(b); p = v; v = w/b
    return np.array(al), np.array(be)
def ground(op, v, k):
    v = v/np.linalg.norm(v); al, be = lanczos(op, v, k); c = tri(al, be)[1][:, 0]; x = np.zeros_like(v); p = np.zeros_like(v); b = 0.
    for i in range(k):
        x += c[i]*v; w = op(v)-b*p; w -= al[i]*v; b = be[i]; p = v; v = w/b
    x /= np.linalg.norm(x); return np.vdot(x, op(x)), x
class Bonds:            # (B); arrays x[n, i, j, k]
    def __init__(s, V, m, N0, K):
        s.V, s.m, s.K = V, m, K; s.n = np.arange(-K, K+1); i, j, k = np.ogrid[0:m+1, 0:m+1, 0:m+1]; q = m-i-j-k; ok = q >= 0; q = np.where(ok, q, 0); r = V-m
        s.a1 = np.where(ok, np.sqrt((q+1.)*i), 0.)[1:]; s.a2 = np.where(ok, np.sqrt((j+1.)*k), 0.)[:, :-1, 1:]
        s.b1 = np.where(ok, np.sqrt((q+1.)*j), 0.)[:, 1:]; s.b2 = np.where(ok, np.sqrt((i+1.)*k), 0.)[:-1, :, 1:]
        s.w = np.where(ok, np.sqrt((i+1.)*j), 0.)[:-1, 1:]/m; s.ik = (i+k)[:, 0, :]; s.jk = (j+k)[0]; s.r = r; s.N0 = N0
        lg = np.array([lgamma(x+1) for x in range(m+1)]); a = np.arange(m+1); b = N0-a; g = (b >= 0) & (b <= r); bb = np.where(g, b, 0)
        D = np.where(g, -(a*(m-a+1.)+bb*(r-bb+1.))/V, 1e6); o = g[:-1] & g[1:]; e = -np.where(o, np.sqrt((a[:-1]+1.)*(m-a[:-1])*bb[:-1]*(r-bb[:-1]+1.)), 0.)/V
        ev, U = np.linalg.eigh(np.diag(D)+np.diag(e, 1)+np.diag(e, -1)); s.E = ev[0]; p = np.abs(U[:, 0]); A = np.minimum(i+k, m); B = np.minimum(j+k, m)
        C = lambda t: lg[m]-lg[t]-lg[m-t]; s.psi = np.exp(.5*np.where(ok, lg[m]-lg[i]-lg[j]-lg[k]-lg[q]-C(A)-C(B), -np.inf))*p[A]*p[B]
    def rest(s, n, side):
        b = (s.N0+n-s.ik)[:, None, :] if side == 0 else (s.N0-n-s.jk)[None]; return np.sqrt(np.where((b >= 0) & (b <= s.r), b*(s.r-b+1.), 0.))
    def dn(s, x, side):
        y = np.zeros_like(x)
        if side == 0: y[:-1] += s.a1*x[1:]; y[:, 1:, :-1] += s.a2*x[:, :-1, 1:]
        else: y[:, :-1] += s.b1*x[:, 1:]; y[1:, :, :-1] += s.b2*x[:-1, :, 1:]
        return y
    def up(s, x, side):
        y = np.zeros_like(x)
        if side == 0: y[1:] += s.a1*x[:-1]; y[:, :-1, 1:] += s.a2*x[:, 1:, :-1]
        else: y[:, 1:] += s.b1*x[:, :-1]; y[:-1, :, 1:] += s.b2*x[1:, :, :-1]
        return y
    def K0n(s, x, n):
        y = -2*s.E*x
        for side in (0, 1): f = s.rest(n, side); d = s.dn(x, side); y -= (s.up(d, side)+f*f*x+s.up(f*x, side)+f*d)/s.V
        return y
    def K0(s, x): return np.stack([s.K0n(x[a], n) for a, n in enumerate(s.n)])
    def W(s, x): y = np.zeros_like(x); y[1:, 1:, :-1] = s.w*x[:-1, :-1, 1:]; return y
    def Wd(s, x): y = np.zeros_like(x); y[:-1, :-1, 1:] = s.w*x[1:, 1:, :-1]; return y
class Product:          # (P); arrays x[n, a, a']
    def __init__(s, V, m, N0, K):
        s.V, s.m, s.K = V, m, K; s.n = np.arange(-K, K+1); a = np.arange(m+1.); up = np.sqrt((a[:-1]+1)*(m-a[:-1])); s.u = up[:, None]*up[None, :]/m**2; r = V-m; s.d = []; s.h = []
        for N in (N0+s.n, N0-s.n):
            b = N[:, None]-a[None]; ok = (b >= 0) & (b <= r); s.d.append(np.where(ok, -(a*(m-a+1)+np.where(ok, b*(r-b+1), 0.))/V, 0.)); bb = b[:, :-1]; o = ok[:, :-1] & ok[:, 1:]
            s.h.append(-np.where(o, up*np.sqrt(np.where(o, bb*(r-bb+1), 0.)), 0.)/V)
        e, v = np.linalg.eigh(np.diag(s.d[0][K])+np.diag(s.h[0][K], 1)+np.diag(s.h[0][K], -1)); s.E = e[0]; p = np.abs(v[:, 0]); s.psi = np.outer(p, p)
    def K0(s, x):
        y = (s.d[0][:, :, None]+s.d[1][:, None, :]-2*s.E)*x; h, g = s.h[0][:, :, None], s.h[1][:, None, :]
        y[:, 1:] += h*x[:, :-1]; y[:, :-1] += h*x[:, 1:]; y[:, :, 1:] += g*x[:, :, :-1]; y[:, :, :-1] += g*x[:, :, 1:]; return y
    def W(s, x): y = np.zeros_like(x); y[1:, 1:, :-1] = x[:-1, :-1, 1:]*s.u; return y
    def Wd(s, x): y = np.zeros_like(x); y[:-1, :-1, 1:] = x[1:, 1:, :-1]*s.u; return y
def run(kind, V, m, rho, E4, ng, EJ, K, k, factor=1.):
    N0 = round(rho*V); T = kind(V, m, N0, K); rho0 = (N0/V)*(1-N0/V); J = EJ/rho0; psi = np.zeros((2*K+1,)+T.psi.shape); psi[K] = T.psi
    need(abs(np.sum(psi**2)-1) < 1e-9 and np.linalg.norm(T.K0(psi)) < 1e-9, 'uncoupled ground state')
    y = T.W(psi); q = np.vdot(y, y); z = T.Wd(y); rv = np.vdot(z, z)/q**2-1; e, w, phi, j = rotor(E4, ng, EJ*factor); f = phi[(j >= -K) & (j <= K)]
    n = T.n.reshape((-1,)+(1,)*T.psi.ndim); op = lambda x: T.K0(x)+E4*(n-ng)**2*x-J/2*(T.W(x)+T.Wd(x)); O = f.reshape(n.shape)*T.psi
    for _ in range(2): E, O = ground(op, O, k)
    need(np.linalg.norm(op(O)-E*O) < 1e-6, 'ground vector'); k0 = np.vdot(O, T.K0(O)); O = n*O; tot = np.vdot(O, O); al, be = lanczos(op, O, 2*k if kind is Bonds else k)
    ee, u = tri(al, be); ww = tot*u[0]**2; ee -= E; a = e[1]-e[0]; s = abs(ee-a) < .2*a; Q = ww[s].sum(); line = (ee[s]*ww[s]).sum()/Q if Q > 1e-9 else ee[np.argmax(ww*(ee > .05))]
    print(f"  V={V} m={m} density {rho} 4E_C={E4} n_g={ng} E_J={EJ}: rel. variance of W*W {rv:.4f} | E_0-e_0 {E-e[0]:+.5f} | <K_0> {k0:.5f} | line {line:.4f} ({a:.4f}), weight {Q:.4f} ({w[1]:.4f}), total {tot:.4f} ({w.sum():.4f})")
    c = []
    for a_, b_ in sorted(zip(ee, ww)):
        if b_ > 1e-7:
            if c and a_-c[-1][0] < 1e-3: c[-1][1] += b_
            else: c.append([a_, b_])
    print("      all levels with weight > 0.0005: "+"  ".join(f"{abs(x):.4f} ({y_:.4f})" for x, y_ in c if y_ > 5e-4), flush=True)
    return abs(line/a-1), abs(Q-w[1]), rv, k0
def uniform(V, rho, E4, ng, J, num, factor=1.):   # (U): Jacobi matrix in the space j_A = j_B = V/2, at most |n| <= 60
    m0 = round(rho*V)-V/2; M = int(min(60, V/2-abs(m0))); n = np.arange(-M, M+1); l = V/2*(V/2+1); up = np.sqrt((l-(m0+n)*(m0+n+1))*(l-(m0-n)*(m0-n-1)))[:-1]/V**2
    e = np.linalg.eigvalsh(np.diag(2*n**2/V+E4*(n-ng)**2)-J/2*(np.diag(up, 1)+np.diag(up, -1))); r = rotor(E4, ng, J*rho*(1-rho)*factor)[0]
    print(f"  V={V}: levels "+' '.join(f'{x:.5f}' for x in e[:num])+' | rotor '+' '.join(f'{x:.5f}' for x in r[:num])); return abs(e[:num]-r[:num]).max()
def second_difference(rng, V=7):  # Proposition 2.5, lower side, on a random graph with weights >= 0
    t = rng.random((V, V))*(rng.random((V, V)) < rng.uniform(.25, 1)); t = np.triu(t, 1); t = t+t.T; conf = np.arange(1 << V); pc = np.array([bin(c).count('1') for c in conf]); E = []
    for N in range(V+1):
        c = conf[pc == N]; ix = {x: i for i, x in enumerate(c)}; M = np.zeros((len(c),)*2)
        for i, x in enumerate(c):
            for p in range(V):
                for q in range(V):
                    if p != q and (x >> p) & 1 and not (x >> q) & 1: M[ix[x ^ (1 << p) ^ (1 << q)], i] -= t[p, q]
        E.append(np.linalg.eigvalsh(M)[0])
    E = np.array(E); return (E[2:]+E[:-2]-2*E[1:-1]).min()
P1, P2 = (.5, .4, .5, .3), (.3, .2, .25, .4)        # density, 4E_C, n_g, E_J
if sys.argv[1:] == ['control']:
    print('rotor with E_J = 2 J rho_0 in place of J rho_0'); a = uniform(100000, .3, .2, .25, 2., 4, 2.) > .05
    b = run(Product, 512, 64, *P1, 8, 300, 2.)[0] > .05; print('RESULT CONTROLS REFUTED' if a and b and not BAD else 'RESULT BAD')
else:
    print('(U) uniform tunnelling'); d = [uniform(V, .3, .2, .25, 2., 4) for V in (100, 1000, 10000, 100000)]; need(d[3] < 2e-4 and d[0] > d[1] > d[2] > d[3], 'Proposition 2.6')
    print('(B) contact bond by bond through m = V^(2/3) sites; the numbers of the rotor in parentheses')
    for p in (P1, P2): d = [run(Bonds, V, m, *p, 5, 120) for V, m in ((27, 9), (64, 16), (125, 25))]; need(all(x > y for u, v in zip(d, d[1:]) for x, y in zip(u, v)) and d[2][0] < .04, 'trend (B)')
    print('(P) contact in product form through m = V^(2/3) sites')
    for p in (P1, P2): d = [run(Product, V, m, *p, 8, k) for V, m, k in ((64, 16, 300), (512, 64, 300), (1728, 144, 400))]; need(all(x > y for u, v in zip(d, d[1:]) for x, y in zip(u, v)) and d[2][0] < .001, 'trend (P)')
    rng = np.random.default_rng(5); mn = min(second_difference(rng) for _ in range(120)); print(f'convexity in the particle number, 120 random graphs with 7 sites and weights >= 0: smallest second difference above -1e-9: {mn > -1e-9}'); need(mn > -1e-9, 'convexity')
    print('RESULT PASS' if not BAD else 'RESULT BAD')
