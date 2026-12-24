#!/usr/bin/env python3
"""Brute-force test of the counting step (4.1), Definitions 4.1 and 4.5, Propositions 4.6 and 6.1 in a one-dimensional toy.
Space: the circle Z/M, M = L*N. Labels: Z/N. A configuration is ANY nonempty subset X of the circle; all 2^M - 1 subsets are listed.
A cell is a gap between two neighbouring particles. Gaps in QUIET or HOT are regular, all others are defects (too close, or a void).
Group = maximal run of defective gaps, total length s <= RHO (the rule); it takes round(s/L) label steps (0 = two or more particles at one site,
>= 2 = empty sites). Sector: the label steps add up to N. zeta: particles -> labels, N maps for each X.
Atoms: groups and hot gaps, each with its interval of labels (a group with 0 label steps: one label). Heavy intervals of labels: the intervals of the
atoms, and every interval of length <= D[k] that contains k atoms, k >= 2: monotone in the set of atoms and NOT additive, as in the paper.
E_A, I'_A, filling of the holes, X_A = I_A^+, separated, irreducible: as in the paper (radius r1; 20 replaced by 1).
Polymer side: families of label sets, a field u on the other labels, fillings that see only u next to their own set. No use of the direct side.
Variants: NEW (filled holes, irreducible); OLD2 (holes not filled: second version of the text); OLD1 (filled, but 'X_A connected' instead of
irreducible: first version). Output: how often each X is produced (must be N for each X), and both partition functions as exact fractions."""
import sys, time, resource
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product

def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 95e6: print('STOPPED: more than 95 MB'); sys.exit(76)
def injections(c):
    """number of ways to choose different elements, one from each set in the list c"""
    f = {0: 1}
    for p in set().union(*c) if c else ():
        g = dict(f)
        for m, v in f.items():
            for i, s in enumerate(c):
                if p in s and not m >> i & 1: g[m | 1 << i] = g.get(m | 1 << i, 0)+v
        f = g
    return f.get((1 << len(c))-1, 0)
def partitions(s):
    if not s: yield []; return
    a, rest = s[0], s[1:]
    for p in partitions(rest):
        yield [[a]]+p
        for i in range(len(p)): yield p[:i]+[[a]+p[i]]+p[i+1:]

class Toy:
    def __init__(t, N, L, quiet, hot, rho, D, r1, rs, up, J, variant):
        t.N, t.L, t.M = N, L, N*L; t.quiet, t.hot, t.rho = set(quiet), set(hot), rho
        t.D = D; t.r1, t.rs, t.up, t.J, t.variant = r1, rs, up, J, variant
        t.z = Fr(3, 7); t.om = {g: Fr(2*g+3, (g*g) % 11+5) for g in range(1, t.M+1)}      # generic positive rational weights of the gaps
        t.IA = lru_cache(None)(t._IA); t.irr = lru_cache(None)(t._irr); t.arcs = lru_cache(None)(t._arcs); t.fin = lru_cache(None)(t._fin)
    def steps(t, s): return (2*s+t.L)//(2*t.L) if t.up else -((-2*s+t.L)//(2*t.L))     # rounding, ties up or down
    def atoms(t, gaps, lab, cyclic):
        """atoms of a sequence of gaps that starts at label lab; None if the rule fails. cyclic: the first gap is regular and follows the last."""
        N = t.N; at = []; n = len(gaps); reg = [g in t.quiet or g in t.hot for g in gaps]; i = 0; hot = []
        while i < n:
            if reg[i]:
                if gaps[i] in t.hot: hot.append((i, lab))
                lab += 1; i += 1; continue
            j = i
            while j < n and not reg[j]: j += 1
            s = sum(gaps[i:j])
            if s > t.rho or i == 0 or (j == n and not cyclic): return None, lab
            m = t.steps(s); at.append(('g', lab % N, m)); lab += m; i = j
        return at+[('h', l % N, 1) for i, l in hot], lab
    def _IA(t, A):
        N = t.N; E = {(c+i) % N for k, c, n in A for i in range(n+1)}               # labels in the closed set E_A
        for i in range(N):
            for j in range(1, N+1):
                if sum((c-i) % N+n <= j for k, c, n in A) >= next((k for k in range(2, 9) if j <= t.D[min(k, len(t.D)-1)]), 99): E.update((i+q) % N for q in range(j+1))
        I = {(l+d) % N for l in E for d in range(-t.r1, t.r1+1)}
        if t.variant != 'OLD2': I |= {l for l in range(N) if (l-1) % N in I and (l+1) % N in I}
        return frozenset(I), frozenset((l+d) % N for l in I for d in (-1, 0, 1))
    def far(t, X, Y): return all(min((a-b) % t.N, (b-a) % t.N) > t.rs for a in X for b in Y)
    def separated(t, P):
        S = [t.IA(tuple(sorted(p)))[1] for p in P]
        return all(t.far(S[i], S[j]) for i in range(len(S)) for j in range(i))
    def _fin(t, A):
        """finest separated partition: join blocks as long as two of them are not far; compared with all partitions if there are at most 4 atoms"""
        P = [[a] for a in A]
        while True:
            q = next(((i, j) for i in range(len(P)) for j in range(i) if not t.separated([P[i], P[j]])), None)
            if q is None: break
            P[q[1]] += P[q[0]]; del P[q[0]]
        if len(A) <= 4:
            Q = max((Q for Q in partitions(list(A)) if t.separated(Q)), key=len); assert {frozenset(p) for p in P} == {frozenset(p) for p in Q}
        return P
    def _irr(t, A):
        if t.variant == 'OLD1': return len(t.comps(t.IA(A)[0])) == 1
        return len(t.fin(A)) == 1
    def comps(t, S):                                                             # components of S: runs with S^+ at distance <= rs joined
        N = t.N; left = set(S); out = []
        while left:
            c = {left.pop()}; todo = list(c)
            while todo:
                a = todo.pop(); near = {b for b in left if min((a-b) % N, (b-a) % N) <= t.rs+2}
                left -= near; c |= near; todo += near
            out.append(frozenset(c))
        return out
    def _arcs(t, k, l):
        """all particle sets strictly between two particles at distance l whose labels differ by k; grouped by the atoms (labels relative)."""
        out = {}
        for bits in range(1 << (l-1)):
            pos = [0]+[i+1 for i in range(l-1) if bits >> i & 1]+[l]; g = [b-a for a, b in zip(pos, pos[1:])]
            if g[0] not in t.quiet and g[0] not in t.hot or g[-1] not in t.quiet and g[-1] not in t.hot: continue
            A, end = t.atoms(g, 0, False)
            if A is None or end != k: continue
            w = t.z**(len(g)-1)
            for x in g: w *= t.om[x]
            e = out.setdefault(tuple(A), [Fr(0), []]); e[0] += w; e[1].append(bits)
        return out
    def direct(t):
        """for each X in the sector with the rule: weight, and whether some I_A is everything"""
        res = {}; allx = bytearray(1 << t.M)                                     # allx: 1 = allowed, some I_A is everything
        for X in range(1, 1 << t.M):
            if not X & 4095: guard()
            p = [i for i in range(t.M) if X >> i & 1]; g = [(b-a) for a, b in zip(p, p[1:]+[p[0]+t.M])]
            i0 = next((i for i, x in enumerate(g) if x in t.quiet or x in t.hot), None)
            if i0 is None: continue
            A, end = t.atoms(g[i0:]+g[:i0], 0, True)
            if A is None or end != t.N: continue
            A = tuple(sorted(A))
            if A:
                P = t.fin(A) if t.variant != 'OLD1' else None
                full = any(t.nohole(t.IA(tuple(sorted(a)))[0]) for a in P) if P else t.nohole(t.IA(A)[0])
            else: full = False
            if full: allx[X] = 1; continue
            w = t.z**len(g)
            for x in g: w *= t.om[x]
            res[X] = (w.numerator, w.denominator)
        return res, allx
    def nohole(t, I): return not any(l not in I and not ((l-1) % t.N in I and (l+1) % t.N in I) for l in range(t.N))   # no cell outside N_I
    def polymer(t):
        N, M = t.N, t.M; full = (1 << M)-1; mult = {}; Z = Fr(0); fams = 0; big = 0; holes = 0
        for bits in range(1 << N):
            S = frozenset(l for l in range(N) if bits >> l & 1)
            if t.nohole(S): continue
            I = t.comps(S); l0 = next(l for l in range(N) if l not in S and not ((l-1) % N in S and (l+1) % N in S))
            if (l0-1) % N in S: pass
            seg = []; l = l0                                                     # segments: (None) quiet cell; (j,p,k,hole labels) arc of N_{I_j}
            while l < l0+N:
                if (l+1) % N not in S: seg.append(None); l += 1; continue
                q = l+1; hol = []
                while q % N in S or ((q-1) % N in S and (q+1) % N in S and q < l0+N):
                    if q % N not in S: hol.append(q-l)
                    q += 1
                seg.append((next(j for j, c in enumerate(I) if (l+1) % N in c), l % N, q-l, hol)); l = q
            na = sum(s is not None for s in seg); nq = len(seg)-na; ok = False
            if hol_forbidden(t, seg): continue
            for q in product(sorted(t.quiet), repeat=nq):
                rest = M-sum(q)
                for ls in compositions(rest, na):
                    f = [t.arcs(s[2], l) for s, l in zip([s for s in seg if s], ls)]
                    if not all(f): continue
                    for ch in product(*[list(d.items()) for d in f]):
                        A = [[] for _ in I]
                        for s, (at, _) in zip([s for s in seg if s], ch): A[s[0]] += [(k, (c+s[1]) % N, n) for k, c, n in at]
                        A = [tuple(sorted(a)) for a in A]
                        if not all(a and t.IA(a)[0] == i and t.irr(a) for a, i in zip(A, I)): continue
                        ok = True; holes += any(s[3] for s in seg if s)
                        # local weight K_I = sum over fillings of z^(n-|I|) prod(gaps); here with the particle sets listed as well
                        base = t.z**(N-len(S))
                        for x in q: base *= t.om[x]
                        if not any(s and s[3] for s in seg):
                            w = base
                            for s, (_, e) in zip([s for s in seg if s], ch): w *= e[0]
                            Z += w*M
                        for sets in product(*[e[1] for _, e in ch]):
                            X = 0; y = 0; iq = ia = 0; m = 1
                            for s in seg:
                                X |= 1 << y
                                if s is None: y += q[iq]; iq += 1; continue
                                X |= sets[ia] << (y+1)
                                if s[3]:                                         # OLD2: u_h may point to any particle that the Lipschitz bound allows
                                    m *= injections([{i for i in range(ls[ia]-1) if sets[ia] >> i & 1 and abs(i+1-t.L*h) <= t.J*h
                                                      and abs(ls[ia]-i-1-t.L*(s[2]-h)) <= t.J*(s[2]-h)} for h in s[3]])
                                y += ls[ia]; ia += 1
                            for r in range(M):
                                Y = (X << r | X >> (M-r)) & full; mult[Y] = mult.get(Y, 0)+m
            fams += ok; big = max(big, len(I) if ok else 0)
        return mult, Z, fams, big, holes

def hol_forbidden(t, seg): return t.variant != 'OLD2' and any(s and s[3] for s in seg)
def compositions(n, k):
    if k == 0:
        if n == 0: yield ()
        return
    for a in range(1, n-k+2):
        for r in compositions(n-a, k-1): yield (a,)+r

def run(name, **kw):
    N = kw['N']; print('---', name, {k: v for k, v in kw.items()})
    for var in ('NEW', 'OLD2', 'OLD1'):
        t0 = time.time(); t = Toy(variant=var, **kw); D, allx = t.direct(); mult, Z, fams, big, holes = t.polymer()
        guard(); hist = {}
        for X in D: hist[mult.get(X, 0)] = hist.get(mult.get(X, 0), 0)+1
        extra = sum(1 for X in mult if X not in D)
        Zd = N*sum((Fr(*D[X]) for X in D), Fr(0))
        Zp = sum((Fr(*D[X])*m for X, m in mult.items() if X in D), Fr(0))
        good = set(hist) == {N} and extra == 0
        print('%-4s allowed X %d, with some I_A everything %d, label sets %d, most polymers %d | multiplicity:number of X %s | extra %d | exact: polymer sum %s direct sum (ratio %.6f)%s | %s  %.0fs %dMB'
              % (var, len(D)+sum(allx), sum(allx), fams, big, dict(sorted(hist.items())), extra, '==' if Zp == Zd else '!=', float(Zp/Zd),
                 (', local K product '+('==' if Z == Zd else '!=')) if var == 'NEW' else '', 'PASS' if good else 'FAILS', time.time()-t0,
                 resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 20)); sys.stdout.flush()
        if not good and var != 'NEW':
            X = min((X for X in set(D) | set(mult) if mult.get(X, 0) != (N if X in D else 0)), key=lambda X: (bin(X).count('1'), X))
            print('     example X =', [i for i in range(t.M) if X >> i & 1], 'counted', mult.get(X, 0), 'times instead of', N if X in D else 0)
        assert var != 'NEW' or (good and Z == Zd and Zp == Zd)

A = sys.argv[1] if len(sys.argv) > 1 else 'small'
if A == 'small':
    run('a', N=8, L=2, quiet=(2, 3), hot=(4,), rho=6, D=(0, 0, 5), r1=0, rs=0, up=True, J=3)
    run('b', N=8, L=2, quiet=(1, 2), hot=(3,), rho=6, D=(0, 0, 3), r1=0, rs=0, up=False, J=3)
    run('c', N=6, L=3, quiet=(3, 4), hot=(2,), rho=7, D=(0, 0, 2), r1=0, rs=0, up=False, J=4)
elif A == 'large':
    run('d', N=9, L=2, quiet=(2, 3), hot=(4,), rho=6, D=(0, 0, 3, 6), r1=0, rs=1, up=True, J=3)
    run('e', N=9, L=2, quiet=(1, 2), hot=(3,), rho=6, D=(0, 0, 3, 7), r1=0, rs=0, up=False, J=3)
    run('f', N=6, L=3, quiet=(2, 3, 4), hot=(5,), rho=8, D=(0, 0, 2), r1=0, rs=0, up=True, J=4)
    run('g', N=9, L=2, quiet=(1, 2), hot=(3,), rho=5, D=(0, 0, 3), r1=1, rs=0, up=False, J=3)
print('RESULT toy_count_1d', A, 'done')
