"""Signs of the electron loops (Lemma 4.2 of the paper).

One species of the Dirac model with hopping in the directions t and x1 only: on "up" columns the
electron steps forward in time, on "down" columns backward; steps to the right carry +1, to the left -1,
and every closed loop carries the factor -1 of a determinant.  The lemma says: every loop has weight +.

Test 1: list all self-avoiding directed loops on small grids and count the negative ones.
Test 2: det(1-K) = permanent(1+|K|) for random positive weights on the bonds.  This holds for all
        weights exactly if all loops are positive.
Control: with the wrong rule (up on columns 0,1, down on columns 2,3) negative loops must appear.
Floating point (test 2) and exact enumeration (test 1); a test on small grids, not a proof."""
import numpy as np

def steps(W, H, up):
    out = {}
    for x in range(W):
        for t in range(H):
            o = []
            s = t + 1 if up(x) else t - 1
            if 0 <= s < H: o.append(((x, s), 1))
            if x + 1 < W: o.append(((x + 1, t), 1))
            if x > 0: o.append(((x - 1, t), -1))
            out[(x, t)] = o
    return out

def loops(W, H, up):
    out = steps(W, H, up); order = {v: i for i, v in enumerate(out)}; res = []
    def walk(start, v, seen, sign):
        for w, g in out[v]:
            if w == start: res.append(-sign * g)
            elif order[w] > order[start] and w not in seen: walk(start, w, seen | {w}, sign * g)
    for s in out: walk(s, s, {s}, 1)
    return res

def permanent(A):
    n = len(A); total = 0.0
    for lo in range(0, 1 << n, 1 << 14):
        m = np.arange(lo, min(1 << n, lo + (1 << 14)))
        bits = ((m[:, None] >> np.arange(n)) & 1).astype(float)
        total += np.sum((-1.0) ** (n - bits.sum(1)) * np.prod(bits @ A.T, axis=1))
    return total

ok = True
for W, H in [(4, 4), (5, 4), (4, 5), (6, 4), (5, 5), (7, 4)]:
    for first in (0, 1):
        r = loops(W, H, lambda x: x % 2 == first); neg = sum(1 for s in r if s < 0); ok &= neg == 0
        print("grid %dx%d, up on %s columns: %5d loops, negative: %d" % (W, H, ("even", "odd ")[first], len(r), neg))
r = loops(4, 5, lambda x: x < 2); neg = sum(1 for s in r if s < 0); ok &= neg > 0
print("control, wrong rule on 4x5: %d loops, negative: %d (must be > 0)" % (len(r), neg))
rng = np.random.default_rng(5)
for W, H in [(4, 4), (3, 5), (6, 3)]:
    out = steps(W, H, lambda x: x % 2 == 0); idx = {v: i for i, v in enumerate(out)}; K = np.zeros((W * H,) * 2)
    for v, o in out.items():
        for w, g in o: K[idx[w], idx[v]] = g * rng.uniform(.3, 1.5)
    # the weight of a loop needs equal numbers of right and left steps only for the sign, so any |K| is allowed
    d = np.linalg.det(np.eye(W * H) - K); p = permanent(np.eye(W * H) + abs(K)); e = abs(d / p - 1); ok &= e < 1e-9
    print("grid %dx%d, random weights: det(1-K) = %.6f, permanent(1+|K|) = %.6f, relative difference %.1e" % (W, H, d, p, e))
print("RESULT signs", "passed" if ok else "FAILED")
