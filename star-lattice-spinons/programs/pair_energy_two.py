# Floating point, program two, written separately from pair_energy_one.cpp. Energy <P_g> of the state with two unpaired spins
# (odd triangles v, u, reference spins q, q') on an a x b torus of cells of the star lattice.
# Inside a hexagon g the coverings are written as explicit vectors of its 24 spins (sparse matrices, column = label);
# outside, the overlaps of all pairs of coverings are computed with 2x2 matrices along the chains of singlets.
# Usage: pair_energy_two.py a b v u        vertex number 2*(x+a*y)+type, type 0 = A, 1 = B
import sys, itertools
import numpy as np, scipy.sparse as sp
a, b, v0, u0 = map(int, sys.argv[1:5]); EPS = np.array([[0., 1.], [-1., 0.]])/np.sqrt(2)
A = lambda x, y: 2*(x % a+a*(y % b)); B = lambda x, y: A(x, y)+1
# edge = (cell of its A end, type j); type 0: A(x,y)-B(x,y), 1: A(x,y)-B(x-1,y), 2: A(x,y)-B(x,y-1); types are anticlockwise at both ends
def at(z, j):
    c = z//2; x, y = c % a, c//a
    if z % 2 == 0: return (z//2, j)
    return ([A(x, y), A(x+1, y), A(x, y+1)][j]//2, j)
ends = {}
for z in range(2*a*b):
    for j in range(3): ends.setdefault(at(z, j), {})[z % 2] = z
other = lambda e, z: ends[e][1-z % 2]
hexagon = lambda x, y: [A(x, y), B(x, y), A(x+1, y), B(x+1, y-1), A(x+1, y-1), B(x, y-1)]
def coverings(verts, edges, odd):
    # sets D of the given edges, two or no edges at every vertex of verts, exactly one at the vertices in odd
    inc = {z: [at(z, j) for j in range(3)] for z in verts}; last = {}
    for k, e in enumerate(edges):
        for z in ends[e].values():
            if z in inc: last.setdefault(k, []); last[k] = [w for w in last[k] if w != z]+[z]
    left = {z: max(k for k, e in enumerate(edges) if z in ends[e].values()) for z in verts}
    out = []; D = set()
    def go(k):
        if k == len(edges): out.append(frozenset(D)); return
        for s in (0, 1):
            if s: D.add(edges[k])
            ok = True
            for z in ends[edges[k]].values():
                if z in inc:
                    d = sum(e in D for e in inc[z])
                    if d > (1 if z in odd else 2) or (left[z] == k and d not in ((1,) if z in odd else (0, 2))): ok = False
            if ok: go(k+1)
            if s: D.discard(edges[k])
    go(0); return out
def triangle_pair(z, D):   # the oriented pair of spins of triangle z that is a singlet, or the single edge at an odd vertex
    J = [j for j in range(3) if at(z, j) in D]
    if len(J) == 2: j, k = J if (J[0]+1) % 3 == J[1] else J[::-1]; return ((z, at(z, j)), (z, at(z, k)))
    return ((z, at(z, J[0])), 'ref') if J else None
total = 0; norm0 = None
for v, u in ((v0, u0), (u0, v0)):
    for x, y in itertools.product(range(a), range(b)):
        g = hexagon(x, y)
        if v not in g: continue
        assert u not in g and len(set(g)) == 6, 'hexagon contains both, or is not embedded'
        E = sorted({at(z, j) for z in g for j in range(3)}); inner = [e for e in E if set(ends[e].values()) <= set(g)]; legs = [e for e in E if e not in inner]
        assert len(inner) == 6 and len(legs) == 6
        bit = {}
        for e in E:
            for z in ends[e].values(): bit[(z, e)] = len(bit)
        outer = [(next(z for z in ends[e].values() if z not in g), e) for e in legs]
        def region(odd):   # explicit vectors: rows = 24 spins (one matrix for each state of the reference spin), columns = labels in base 3
            data = [([], [], []), ([], [], [])]
            for D in coverings(g, E, odd):
                bonds = [((ends[e][0], e), (ends[e][1], e)) for e in E if e not in D]
                for z in g:
                    t = triangle_pair(z, D)
                    if t: bonds.append(t)
                free = [t for t in range(6) if legs[t] in D]
                n = len(bonds); s = (np.arange(2**n)[:, None] >> np.arange(n)) & 1    # state of the leading spin of each singlet
                row = np.zeros(2**n, dtype=np.int64); ref = np.zeros(2**n, dtype=np.int64); amp = np.prod(np.where(s == 0, 1., -1.), axis=1)*2**(-n/2)
                for k, (p, q) in enumerate(bonds):
                    row += s[:, k] << bit[p]
                    if q == 'ref': ref = 1-s[:, k]
                    else: row += (1-s[:, k]) << bit[q]
                for z in itertools.product((0, 1), repeat=len(free)):
                    col = sum(3**t*(1+f) for t, f in zip(free, z)); r = row+sum(f << bit[outer[t]] for t, f in zip(free, z))
                    for m in (0, 1):
                        sel = ref == m; data[m][0].append(amp[sel]); data[m][1].append(r[sel]); data[m][2].append(np.full(sel.sum(), col))
            return [sp.csc_matrix((np.concatenate(d[0]), (np.concatenate(d[1]), np.concatenate(d[2]))), shape=(2**24, 729)) for d in data if d[0]and sum(map(len, d[0]))]
        X = region(())[0]; Y = region((v,)); rho = (X.T@X).toarray(); rv = sum((M.T@M).toarray() for M in Y); cross = [(X.T@M).toarray() for M in Y]
        even = np.flatnonzero(rho.diagonal() > 0); inv = np.linalg.inv(rho[np.ix_(even, even)]); proj = sum(M[even].T@inv@M[even] for M in cross)
        # surroundings
        rest = [z for z in range(2*a*b) if z not in g]; F = legs+[e for e in sorted(ends) if e not in E]; lab = {o: t for t, o in enumerate(outer)}
        layers = []
        for D in coverings(rest, F, (u,)):
            partner = {}
            for e in F[6:]:
                if e not in D: p, q = (ends[e][0], e), (ends[e][1], e); partner[p] = (q, EPS); partner[q] = (p, EPS.T)
            for z in rest:
                t = triangle_pair(z, D)
                if t: partner[t[0]] = (t[1], EPS); partner[t[1]] = (t[0], EPS.T)
            layers.append((partner, [t for t in range(6) if legs[t] in D]))
        N = np.zeros((729, 729))
        for i1, (P1, S1) in enumerate(layers):
            for i2 in range(i1, len(layers)):
                P2, S2 = layers[i2]; P = (P1, P2); seen = set(); strands = []; factor = 1.
                for lay, S in ((0, S1), (1, S2)):
                    for t in S:
                        if (lay, t) in seen: continue
                        node, M = P[lay][outer[t]]; l = lay
                        if node in lab: end = (l, lab[node])
                        else:
                            while True:
                                seen.add(node); l = 1-l; node, m = P[l][node]; M = M@m
                                if node in lab: end = (l, lab[node]); break
                        seen.add((lay, t)); seen.add(end); strands.append(((lay, t), end, M))
                for node in P1:
                    if node in seen or node in lab: continue
                    M = np.eye(2); cur = node
                    while True:
                        cur, m = P1[cur]; M = M@m; seen.add(cur); cur, m = P2[cur]; M = M@m; seen.add(cur)
                        if cur == node: break
                    factor *= np.trace(M)
                codes = [(0, 0, factor)]
                for (l1, t1), (l2, t2), M in strands:
                    codes = [(c1+(3**t1*(1+s) if l1 == 0 else 0)+(3**t2*(1+r) if l2 == 0 else 0), c2+(3**t1*(1+s) if l1 else 0)+(3**t2*(1+r) if l2 else 0), f*M[s, r])
                             for c1, c2, f in codes for s in (0, 1) for r in (0, 1) if M[s, r] != 0]
                for c1, c2, f in codes:
                    N[c1, c2] += f
                    if i1 != i2: N[c2, c1] += f
        norm = (rv*N).sum(); p = 1-(proj*N).sum()/norm; total += p
        print(f'  hexagon ({x},{y}) at {"v" if v == v0 else "u"}: labels {len(even)} {np.count_nonzero(rv.diagonal())}, coverings outside {len(layers)}, norm^2 {norm:.4f}, <P_g> = {p:.6f}', flush=True)
print(f'RESULT two: torus {a}x{b} v {v0} u {u0} energy of the pair {total:.6f}')
