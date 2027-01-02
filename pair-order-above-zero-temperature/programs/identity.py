# The identity 2 Q(h) = Q(h^l) + Q(h^r) - 2 |L1 - R1 - W_c u|^2 (Lemma 1) and Q <= 0, on the ring of four vertices = one face, with the words of words.py and with random numbers.
# Floating point; not used in the proof.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math, numpy as np
import words
from words import Model, mem
def Q_and_rest(F, v, B, w, h):
    # labels j with weights w[j]; F[j] vertex, v[j] bond weight, B[j] operator W on the bond; ring Tr F W0 F W1 F W2 F W3; planes through the bonds 0 and 2
    def Q(h):
        q = 0
        for j in range(len(w)):
            r = np.sqrt(v[j]); G = F[j]*v[j][None, :]; K1 = F[j] @ (r[:, None]*B[j]*r[None, :]); K2 = F[j] @ (r[:, None]*(B[j] @ B[j])*r[None, :]); t = lambda M: np.sum((M[0] @ M[1])*(M[2] @ M[3]).T)
            for l in range(4):
                for m in range(4):
                    X = [G]*4
                    if l == m: X[l] = K2
                    else: X[l] = X[m] = K1
                    q += w[j]*h[l]*h[m]*t(X)
        return q
    s = 0
    for j in range(len(w)):
        r = np.sqrt(v[j]); R = r[:, None]*F[j]*r[None, :]; u = R @ R; L1 = h[1]*R @ B[j] @ R; R1 = (h[3]*R @ B[j] @ R).T; Wu = h[0]*B[j].T @ u+h[2]*u @ B[j].T; s += w[j]*np.sum((L1-R1-Wu)**2)
    return Q(h), Q([0, h[1], 0, -h[1]]), Q([0, -h[3], 0, h[3]]), s, Q
bad = 0
def say(ok, text):
    global bad
    bad += (not ok); print(("PASS " if ok else "FAIL ")+text, flush=True)
rng = np.random.default_rng(11)
def top(Q):
    E = np.eye(4); H = np.array([[(Q(E[a]+E[b])-Q(E[a]-E[b]))/4 for b in range(4)] for a in range(4)]); return np.linalg.eigvalsh(H).max()/abs(H).max()
for name, M, kf in (("M=1, K=0", 1, 0.), ("M=1, K>0", 1, .8), ("M=2, K>0", 2, .8)):
    m = Model(M, 1, 2., .8 if M == 1 else .4, kf, .3, 6); m.prep([1.], [1.]); J = {}; [J.__setitem__(cl, J.get(cl, 0)+x) for cl, x in m.js()]; J = list(J.items()); P = [[d[cl] for cl, _ in J] for d in (m.F, m.v, m.B)]; P[1] = [x[0] for x in P[1]]; P[2] = [x[0] for x in P[2]]; w = [x for _, x in J]; e = 0
    for _ in range(5):
        h = rng.normal(size=4); q, ql, qr, s, Q = Q_and_rest(*P, w, h); e = max(e, abs(2*q-ql-qr+2*s)/(abs(ql)+abs(qr)+2*s))
    g = top(Q); say(e < 1e-11 and g <= 1e-12, f"{name}, words up to length 6: identity holds, relative error {e:.1e}; largest eigenvalue of Q / largest entry {g:.3f} <= 0")
def rand(sym=False, wneg=False, nolabel=False):
    N = 5; J = 3; F = []; v = []; B = []
    for _ in range(J):
        a = rng.normal(size=(N, N)); F.append(a+a.T); v.append(rng.random(N)); b = rng.normal(size=(N, N)); B.append(b+b.T if sym else b-b.T)
    return F, v, B, [1., 1., -3. if wneg else 1.]
e = 0; g = -9
for _ in range(300):
    X = rand(); h = rng.normal(size=4); q, ql, qr, s, Q = Q_and_rest(*X, h); e = max(e, abs(2*q-ql-qr+2*s)/(abs(ql)+abs(qr)+2*s)); g = max(g, top(Q))
say(e < 1e-10 and g <= 1e-12, f"300 random real networks with a face label: identity, largest relative error {e:.1e}; largest eigenvalue of Q / largest entry {g:.4f} <= 0")
for kw, t in (({"sym": True}, "W symmetric instead of antisymmetric"), ({"wneg": True}, "a negative weight of a face label (K < 0)")):
    g = max(top(Q_and_rest(*rand(**kw), np.ones(4))[4]) for _ in range(100)); say(g > .01, f"control, must fail: {t}: largest eigenvalue of Q / largest entry {g:+.3f} > 0")
print(f"peak {mem():.0f} MB"); print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")
