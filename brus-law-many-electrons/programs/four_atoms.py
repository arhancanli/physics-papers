"""Four atoms in full second quantisation (bit strings with fermion signs), built from Section 1 of the paper only.
Compares E = E_1 - E_0 with the lowest eigenvalue of h_2 - lambda^2 P.   usage: four_atoms.py"""
import itertools, os, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pair_formulas import Atoms, lowest

SITES = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
AT = Atoms(SITES, te=1.0, th=0.5, omega=20.0, d=1.3, v0=0.7)
ORB = {"A": {"v": 0, "c": 1, "s": 2, 1: 3, 2: 4, 3: 5, "size": 6}, "B": {"s": 0, 1: 1, 2: 2, 3: 3, "c": 4, "size": 5}}


def act(ops, state):
    """apply a word of fermion operators, right to left; ops = [(kind, orbital), ...], kind +1 creation, -1 annihilation"""
    sign = 1
    for kind, o in reversed(ops):
        if (state >> o & 1) == (kind == 1): return None
        if bin(state & ((1 << o) - 1)).count("1") % 2: sign = -sign
        state ^= 1 << o
    return state, sign


def sector(model, pairs):
    """all states with `pairs` conduction electrons and `pairs` holes"""
    o = ORB[model]; n = AT.n; where = lambda x, a: x*o["size"] + o[a]; out = []
    for holes in itertools.combinations(range(n), pairs):
        for els in itertools.combinations(range(n), pairs):
            shell = [("s", 1, 2, 3) if (model == "A" or x not in holes) else (None,) for x in range(n)]
            for conf in itertools.product(*shell):
                st = sum(1 << where(x, "c") for x in els) + sum(1 << where(x, a) for x, a in enumerate(conf) if a is not None)
                if model == "A": st += sum(1 << where(x, "v") for x in range(n) if x not in holes)
                out.append(st)
    return out


def ground(model, pairs, lam):
    o = ORB[model]; n = AT.n; where = lambda x, a: x*o["size"] + o[a]; states = sector(model, pairs); index = {s: i for i, s in enumerate(states)}
    I, J, W = [], [], []
    def put(j, res, val):
        if res and res[0] in index: I.append(index[res[0]]); J.append(j); W.append(val*res[1])
    band = "v" if model == "A" else "s"
    for j, st in enumerate(states):
        occ = lambda x, a: st >> where(x, a) & 1
        shell = [sum(occ(x, a) for a in ("s", 1, 2, 3)) for x in range(n)]
        hole = [1 - occ(x, "v") for x in range(n)] if model == "A" else [1 - s for s in shell]
        q = [(2 if model == "A" else 1) - shell[x] - occ(x, "c") - (occ(x, "v") if model == "A" else 0) for x in range(n)]
        e = sum(6*AT.te*occ(x, "c") + 6*AT.th*hole[x] + AT.omega*(shell[x] - occ(x, "s")) - lam*AT.v0*occ(x, "c")*hole[x] for x in range(n))
        e += lam*sum(q[x]*q[y]*AT.inv[x, y] for x in range(n) for y in range(x)); put(j, (st, 1), e)
        dip = lambda x, k, s: [r for r in (act([(1, where(x, k)), (-1, where(x, "s"))], s), act([(1, where(x, "s")), (-1, where(x, k))], s)) if r]
        for x in range(n):
            for y in range(n):
                if AT.near[x, y]:
                    put(j, act([(1, where(x, "c")), (-1, where(y, "c"))], st), -AT.te)          # electron hops with -t_e
                    if model == "A" or shell[x] == 0: put(j, act([(1, where(x, band)), (-1, where(y, band))], st), AT.th)   # valence electron: +t_h
                if x == y: continue
                for k in (1, 2, 3):
                    for s1, g1 in dip(y, k, st):
                        if q[x]: put(j, (s1, g1), -lam*AT.d*q[x]*AT.G[y, x, k-1])
                        if x < y:
                            for l in (1, 2, 3):
                                for s2, g2 in dip(x, l, s1): put(j, (s2, g1*g2), lam*AT.d**2*AT.T[x, y, l-1, k-1])
    H = sp.csr_matrix((W, (I, J)), shape=(len(states),)*2); assert abs(H - H.T).max() < 1e-12
    return sl.eigsh(H, k=1, which="SA", tol=1e-13, ncv=40)[0][0], len(states)


if __name__ == "__main__":
    worst = 0
    for model, P in (("A", AT.P_A()), ("B", AT.P_B())):
        for lam in (0.05, 0.1, 0.2, 0.4, 0.8):
            (e1, n1), (e0, n0) = ground(model, 1, lam), ground(model, 0, lam)
            E = e1 - e0; bare = lowest(AT.h2(lam)); eff = lowest(AT.h2(lam) - lam**2*P); c = (E - eff)/lam**3; worst = max(worst, abs(c))
            print(f"Model {model} lambda {lam:4.2f} states {n1}/{n0} E {E:.10f} (E-E_2b)/lambda^2 {(E-bare)/lam**2:+.6f} (E-inf spec(h_2-lambda^2 P))/lambda^3 {c:+.5f}", flush=True)
    print("RESULT", "PASSED" if worst < 0.1 else "FAILED", f"largest |E - inf spec|/lambda^3 = {worst:.4f}")
