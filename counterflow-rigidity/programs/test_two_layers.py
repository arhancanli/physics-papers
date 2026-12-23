"""Test A. Exact diagonalisation of the two-layer model in the original charge basis (n_1,n_2) on rings of 4 and 6 sites; charges cut at |n| <= c. Floating point; not part of the proofs.
 A1 Lemma 3.1 with random fields and random shifts h.  A2 inequality (2.6) with random fields and random W; control: price divided by 3.
 A3 common twist, relative twist, gap for net charge, one-layer coherence and condensate at the same parameters, against the bounds of Section 2 for d = 1."""
import itertools, sys, resource
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(3); bad = 0
def need(name, cond):
    global bad
    print(("ok      " if cond else "FAILED  ")+name); bad += not cond
class Sys:
    def __init__(s, L, c, q1=0, q2=0, Q=None):
        one = np.array(list(itertools.product(range(-c, c+1), repeat=L)), dtype=np.int8); tot = one.sum(1); parts = []
        for a in range(tot.min(), tot.max()+1):
            for b in range(tot.min(), tot.max()+1):
                if (Q is None and (a, b) == (q1, q2)) or (Q is not None and a+b == Q):
                    A, B = one[tot == a], one[tot == b]; parts.append(np.hstack([np.repeat(A, len(B), 0), np.tile(B, (len(A), 1))]))
        s.q = np.vstack(parts); s.L, s.c = L, c; s.w = (2*c+3)**np.arange(2*L, dtype=np.int64); key = (s.q.astype(np.int64)+c+1)@s.w; s.o = np.argsort(key); s.sk = key[s.o]
        e = np.eye(L, dtype=int); z = np.zeros(L, int); f = lambda x: e[x]-e[(x+1) % L]
        s.b1 = [s.move(np.r_[f(x), z]) for x in range(L)]; s.b2 = [s.move(np.r_[z, f(x)]) for x in range(L)]; s.b3 = [s.move(np.r_[f(x), -f(x)]) for x in range(L)]
        s.v = [s.move(np.r_[e[x], -e[x]]) for x in range(L)] if Q is not None else None
        q = s.q.astype(float); s.N2 = ((q[:, :L]+q[:, L:])**2).sum(1); s.m2 = ((q[:, :L]-q[:, L:])**2).sum(1)
    def move(s, d):
        w = s.q.astype(np.int64)+np.array(d); ok = np.nonzero(np.abs(w).max(1) <= s.c)[0]; k = (w[ok]+s.c+1)@s.w; pos = np.minimum(np.searchsorted(s.sk, k), len(s.sk)-1); g = s.sk[pos] == k
        return sp.csr_matrix((np.ones(g.sum()), (s.o[pos[g]], ok[g])), shape=(len(s.q),)*2)
    def ham(s, Uc, u, J, t1, t2, A1, A2, h=None):
        M = sum((s.b1[x]*(-t1/2*np.exp(-1j*A1[x]))+s.b2[x]*(-t2/2*np.exp(-1j*A2[x]))+s.b3[x]*(-J/2*np.exp(-1j*(A1[x]-A2[x]))) for x in range(s.L)), sp.csr_matrix((len(s.q),)*2, dtype=complex)); d = Uc/2*s.N2+u/8*s.m2
        if h is not None:
            for x in range(s.L): M = M+s.v[x]*(-J/2*np.conj(h[x]))+s.v[(x+1) % s.L]*(J/2*np.conj(h[x])*np.exp(1j*(A1[x]-A2[x])))
            d = d+J*(np.abs(h)**2).sum()/2
        return M+M.getH()+sp.diags(d)
def low(H, vec=False):
    r = eigsh(H, k=1, which='SA', return_eigenvectors=vec, tol=1e-9); return r if vec else r[0]
ctl = []; L = 4; z = np.zeros(L); S = Sys(4, 2, Q=0); B = Sys(4, 2)
print("A1, A2: ring of 4, total charge 0, |n| <= 2,", len(S.q), "states")
for Uc, u, J, t1, t2 in ((8, 2, 1, .5, .5), (2, 3, 1, 1, .3)):
    E0 = low(S.ham(Uc, u, J, t1, t2, z, z)); w = 9; f = 0; r = r3 = 0; Eb = low(B.ham(Uc, u, J, t1, t2, z, z))
    for it in range(2):
        A1, A2 = rng.uniform(-3, 3, (2, L)); h = (rng.normal(size=L)+1j*rng.normal(size=L))*[.05, .5][it]
        w = min(w, low(S.ham(Uc, u, J, t1, t2, A1, A2, h))-E0); s2 = J*(abs(h)**2).sum()/2; f = max(f, (E0-low(S.ham(Uc, u, J, t1, t2, z, z, h))+s2)/s2)
    for it in range(10):
        A1, A2 = rng.uniform(-3, 3, (2, L)); a = A1-A2; D = 2*np.eye(L, dtype=complex)
        for x in range(L): y = (x+1) % L; D[x, y] -= np.exp(1j*a[x]); D[y, x] -= np.exp(-1j*a[x])
        W = rng.random(L)**2+.02; C = np.linalg.inv(np.linalg.cholesky(D)); W *= .999/np.linalg.eigvalsh(C@np.diag(W)@C.conj().T).max(); rt = lambda M: np.sqrt(np.maximum(np.linalg.eigvalsh(M), 0)).sum()
        dE = low(B.ham(Uc, u, J, t1, t2, A1, A2))-Eb
        for s in (.1, .3, .6, 1): c = np.sqrt(J*u/2)*(rt(D)-rt(D-s*np.diag(W))); g = J/2*s*W.sum(); r = max(r, g/(dE+c)); r3 = max(r3, g/(dE+c/3))
    need(f"U_c={Uc} u={u} J={J} t=({t1},{t2}): E(A,h)-E_0 = {w:.4f} >= 0, factor needed before |h|^2: {f:.4f} <= 1", w >= 0 and f <= 1)
    need(f"   inequality (2.6): needed/allowed {r:.4f} <= 1", r <= 1); ctl.append(r3); print(f"        control, price divided by 3: needed/allowed {r3:.4f}")
need(f"control: with the price divided by 3 inequality (2.6) fails somewhere, as it must (largest ratio {max(ctl):.4f} > 1)", max(ctl) > 1)
def G1(L, q): return np.mean(1/(1-q*np.cos(2*np.pi*np.arange(L)/L)))-1
print("A3: common twist, relative twist, gap, coherence; bounds of Theorems 2.3, 2.4 with d = 1 and the best q")
for L, c, ps in ((4, 2, [(12, 2, 1, .5, .5), (40, .5, 2, .9, .1), (12, 30, .01, .5, .5)]), (6, 1, [(12, 2, 1, .5, .5), (40, 2, 1, .5, .5)])):
    B, BQ = Sys(L, c), [Sys(L, c, 1, 0), Sys(L, c, 0, 1)]; qs = np.linspace(0, .95, 4000); f = np.array([q*np.exp(-G1(L, q))/(1+G1(L, q)/2) for q in qs]); i = int(np.argmax(f)); k, g = f[i], G1(L, qs[i]); o = np.ones(L)/L; z = np.zeros(L)
    for Uc, u, J, t1, t2 in ps:
        t = t1+t2; ev, vec = low(B.ham(Uc, u, J, t1, t2, z, z), True); E0 = ev[0]; v = vec[:, 0]; E = lambda a, b: low(B.ham(Uc, u, J, t1, t2, a*o, b*o))
        com = E(np.pi, np.pi)-E0; rel = E(np.pi/2, -np.pi/2)-E0; both = abs(E(2.5, 1.5)-E(.5, -.5)); eps = Uc*g/2*L*(4*t/(k*Uc))**L; gap = min(low(b.ham(Uc, u, J, t1, t2, z, z)) for b in BQ)-E0
        e = np.eye(L, dtype=int); m = L//2; c1 = abs(v.conj()@(B.move(np.r_[e[0]-e[m], z.astype(int)])@v)); cx = abs(v.conj()@(B.move(np.r_[e[0]-e[m], e[m]-e[0]])@v)); q0 = qs[np.argmax(f >= 4*t/Uc)]; dec = np.exp(G1(L, q0))*q0**m/(1-q0)
        need(f"L={L} U_c={Uc} u={u} J={J} t=({t1},{t2}): common twist pi {com:.2e}, common shift 2 on a relative twist 1 {both:.2e}, both <= {eps:.2e}; gap {gap:.3f} >= {Uc/2-2*t/k:.3f}; <u_1 u_1*>({m}) {c1:.2e} <= {dec:.2e}", max(com, both) <= eps and com >= 0 and gap >= Uc/2-2*t/k and c1 <= dec)
        need(f"   upper bound for the relative twist pi: {rel:.4f} <= {(J+t/4)*np.pi**2/2/L:.4f}; exciton correlation {cx:.3f}", rel <= (J+t/4)*np.pi**2/2/L)
        if J >= 1: need("   control: the common twist does not cost what a relative one does", com < rel/50)
print("memory", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6), "MB"); print("RESULT ok" if bad == 0 else "RESULT failed"); sys.exit(bad != 0)
