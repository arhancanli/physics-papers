# Floating-point tests that try to refute single steps of the proof by direct diagonalisation; no part of the proof. usage: tests.py BINDIR TABLES
# T1: random backgrounds on a 14 x 14 torus, seven values of U: (a) Delta(s) >= c n_bad(s); (b) Delta(s) >= D(C) for every light and heavy cluster; (c) l_1 >= U/2 - theta(C);
#     (d) energy of one hole for this background - (upper bound of E_2)/2 >= d; (e) the parity rules for the further bad bonds.
# T2: patches on a 28 x 28 torus: Delta and the levels against the certified bounds.
import sys, numpy as np
sys.argv = [sys.argv[0]]+sys.argv[1:]
from certificate import *
BIN, TAB = sys.argv[1:3]; G = [0]+[int(l.split()[1]) for l in open(TAB+'/G.txt') if l[0].isdigit()]; fl = lambda x: float(x.mid()) if hasattr(x, 'mid') else float(x.p)/float(x.q)
def lattice(L):
    ix = lambda x, y: (x % L)*L+y % L; A = np.zeros((L*L, L*L))
    for x in range(L):
        for y in range(L):
            for q in (ix(x+1, y), ix(x, y+1)): A[ix(x, y), q] = A[q, ix(x, y)] = 1
    return A, np.array([1. if (x+y) % 2 else -1. for x in range(L) for y in range(L)]), ix
def data(A, ev, s, U):
    w = np.linalg.eigvalsh(np.diag(U/2*s)-A); n = int((s < 0).sum()); D = .5*(np.sqrt(ev**2+U*U/4).sum()-np.abs(w).sum()); e0 = -.5*np.sqrt(ev**2+U*U/4).sum()-U*len(s)/4
    return D, -w[n-1], -w[n-2], w[:n-1].sum()-U/2*(len(s)-n)-e0, w[:n-2].sum()-U/2*(len(s)-n)-e0
def clusters(A, s, v):
    seen, out = set(), []
    for i in np.nonzero(s == v)[0]:
        if i in seen: continue
        st, cc = [i], []; seen.add(i)
        while st:
            p = st.pop(); cc.append(p)
            for q in np.nonzero(A[p])[0]:
                if s[q] == v and q not in seen: seen.add(q); st.append(q)
        out.append(cc)
    return out
L = 14; A, ch, ix = lattice(L); ev = np.linalg.eigvalsh(A); nb = [np.nonzero(A[i])[0] for i in range(L*L)]; rng = np.random.default_rng(5); bad = 0
for u, d in ((7, .004), (7.3, .01), (8.2, .025), (10, .04), (12, .08), (20, .04), (40, .015)):
    U = fmpq(int(round(u*1000)), 1000); cell = Cell(U, U); c = fl(constant(U, U, cell.xmin, cell.xmax)); e2 = min(data(A, ev, np.array([-1. if (i//L-5, i % L-6) in set(z) else ch[i] for i in range(L*L)]), u)[4] for z in SHAPES.values()); m = [9.]*4; par = 0; cnt = 0
    for T in range(160):
        s = ch.copy()
        if T % 8 == 7: s = rng.choice([-1., 1.], L*L)
        else:
            q = [ix(7, 6)]; s[q[0]] = -1
            for _ in range(rng.integers(0, 7)): r = nb[nb[q[rng.integers(len(q))]][rng.integers(4)]][rng.integers(4)]; s[r] = -1; q.append(r)
            near = [y for z in q for y in nb[z]]+[y for z in q for t in nb[z] for y in nb[t]]
            for _ in range(rng.integers(0, 6)*(T % 2)): s[near[rng.integers(len(near))]] *= -1
        D, l1, _, E1, _ = data(A, ev, s, u); nbad = ((s[:, None] == s[None, :])*(A > 0)).sum()/2; cnt += 1; m[0] = min(m[0], D-c*nbad); m[3] = min(m[3], E1-e2/2-d)
        light, heavy = clusters(A, s, -1), clusters(A, s, 1); top = lambda z: np.linalg.eigvalsh(A[np.ix_(z, z)])[-1]; la = [top(z) for z in light]; k = int(np.argmax(la)); cp = lambda z: [(p//L, p % L) for p in z]
        inside = lambda z: len(z) > 1 and min(min(p) for p in cp(z)) > 1 and max(max(p) for p in cp(z)) < L-2
        for z in light+heavy:
            if inside(z) and len(z) < 26 and T < 60: m[1] = min(m[1], D-fl(cell.lower(cp(z))))
        if inside(light[k]) and len(light) > 1:
            C = canon(cp(light[k])); r = max(la[i] for i in range(len(la)) if i != k); a = max(top(z) for z in heavy) if heavy else 0
            m[2] = min(m[2], l1-(u/2-fl(theta(C, U, int(r*UNIT)+1, int(a*UNIT)+1, int(la[k]*UNIT)+1))))
            S = set(C); H = {(x+i, y+j) for x, y in C for i, j in N4}-S; f = sum(((x+1, y) in H)+((x, y+1) in H) for x, y in H); e = A[np.ix_(light[k], light[k])].sum()/2; j = nbad-e-f; o1, closed = plaquettes(C); par += j < o1 or (e+f+j) % 2 != 0 or (closed and j in (1, 2, 3))
    fail = min(m) < -1e-9 or par > 0; bad += fail; print(f'T1 U={u}: {cnt} backgrounds; smallest Delta-c*n_bad {m[0]:.2e}, Delta-D(C) {m[1]:.2e}, l1-(U/2-theta) {m[2]:.2e}, E1-E2/2-d {m[3]:.4f}, parity violations {par}', 'REFUTED' if fail else 'ok', flush=True)
L = 28; A, ch, ix = lattice(L); ev = np.linalg.eigvalsh(A)
for u, nm in ((7, '3x1'), (9, '3x2'), (12, '3x2'), (20, '4x2'), (30, '4x2'), (50, '5x3')):
    U = fmpq(u); C = star(SHAPES[nm]); s = ch.copy(); par = (SHAPES[nm][0][0]+SHAPES[nm][0][1]) % 2
    for x, y in SHAPES[nm]: s[ix(x+8, y+9)] = -1
    D, l1, l2, _, E2_ = data(A, ev, s, u); b1, b2 = map(fl, levels(C, U)); DU = fl(Cell(U, U).upper(C)); ok = -1e-9 < DU-D < 1e-6 and 0 <= b1-l1 < 3e-6 and 0 <= b2-l2 < 3e-6 and abs(E2_-D-l1-l2) < 1e-8; bad += not ok
    print(f'T2 U={u} patch {nm}: Delta {D:.9f} certified {DU:.9f}; levels {l1:.7f} {l2:.7f} certified {b1:.7f} {b2:.7f}', 'ok' if ok else 'REFUTED', flush=True)
print(f'RESULT tests: refuted {bad}', 'OK' if not bad else 'FAIL'); sys.exit(bad > 0)
