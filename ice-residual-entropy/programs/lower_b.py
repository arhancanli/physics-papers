"""Lower bound, program B.  usage: lower_b.py BINARY SCRATCHFILE LATTICE n1,n2,... [both]
Counts arrows (n = 1 if the arrow points to the oxygen of the first class; every oxygen has two bonds with n = 1); no loop expansion.
W^(2 per) >= (16/2^dE)^per lam(R+0)/lam(R), lam = growth in one step of `per` layers, dE = bonds per layer that touch R+0 but not R.
Everything is an integer; the decimals are the largest ones allowed by exact comparison."""
import itertools, json, math, os, subprocess, sys
C = lambda f, r: math.comb(f, r) if 0 <= r <= f else 0
STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))

def order(cells):
    best = None
    for f in ((1, .01), (.01, 1), (1, 1.01), (1, -.99), (1, .5), (-.5, 1), (1, .3), (1, -.01), (.5, 1), (1, -.5)):
        o = sorted(cells, key=lambda c: f[0]*c[0]+f[1]*c[1]); ix = {c: i for i, c in enumerate(o)}; m = 0
        for i in range(len(o)):
            m = max(m, sum(1 for c in o[:i+1] for d in STEPS if ix.get((c[0]+d[0], c[1]+d[1]), -1) > i))
        if best is None or m < best[0]: best = (m, o)
    return best[1]

def operators(lat, cells):
    """one operator per column and layer; bonds in the layer: A(c)-B(c), A(c)-B(c+(1,0)), A(c)-B(c+(0,1))"""
    o = order(cells); ix = {c: i for i, c in enumerate(o)}; L = []; E = 0
    for lay in range(2 if lat == 'H' else 1):
        slot = {}; used = set()
        for c in o:
            j, k = c; atB = [((j-1, k), c), ((j, k-1), c)]; atA = [(c, (j+1, k)), (c, (j, k+1))]   # (column of A, column of B)
            B = [b for b in atB if b[0] in ix]; A = [b for b in atA if b[1] in ix]; fB = 2-len(B); fA = 2-len(A)
            legs = [(b, 'B') for b in B]+[(b, 'A') for b in A]
            old = [l for l in legs if l[0] in slot]; new = [l for l in legs if l[0] not in slot]
            so = [slot.pop(l[0]) for l in old]; sn = []
            for q in range(len(new)):
                if q < len(so): sn.append(so[q])
                else:
                    s = next(s for s in range(64) if s not in used); used.add(s); sn.append(s)
            for l, s in zip(new, sn): slot[l[0]] = s
            for s in so[len(new):]: used.discard(s)
            E = max(E, max([s for s in used | set(so)], default=-1)+1)
            pos = [('v', ix[c])]+[('s', s) for s in (so if len(so) >= len(sn) else sn)]
            K = len(pos); M = [[0]*(1 << K) for _ in range(1 << K)]
            for oi in itertools.product((0, 1), repeat=1+len(old)):
                for ni in itertools.product((0, 1), repeat=1+len(new)):
                    vB, vA = (oi[0], ni[0]) if lay == 0 else (ni[0], oi[0])
                    count = lambda side, v: v+sum(x for x, l in zip(oi[1:], old) if l[1] == side)+sum(x for x, l in zip(ni[1:], new) if l[1] == side)
                    b, a = count('B', vB), count('A', vA)
                    M[sum(x << q for q, x in enumerate(ni))][sum(x << q for q, x in enumerate(oi))] = sum(C(fB, 2-b-d)*C(fA, 2-a-d) for d in (0, 1))
            L.append((pos, M))
        assert not slot
    return len(o), E, L

def rate(lat, cells, mode):
    n, E, L = operators(lat, cells)
    with open(sys.argv[2], 'w') as f:
        print(n, E, len(L), file=f)
        for pos, M in L:
            print(len(pos), *[p if t == 'v' else n+p for t, p in pos], file=f); print(*[x for r in M for x in r], file=f)
    r = subprocess.run([sys.argv[1], sys.argv[2], mode, '12', '2'], capture_output=True, text=True)
    if r.returncode: sys.exit('failed: '+r.stdout)
    return [int(x) for x in r.stdout.split()]

lat = sys.argv[3]; per = 2 if lat == 'H' else 1
data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'columns.json')))[lat]
sets = [[tuple(c) for c in data[:int(n)]] for n in sys.argv[4].split(',')]
control = len(sys.argv) > 5
if control: sets = [[(-1, 0), (0, -1), (1, -1), (-1, 1), (1, 0), (0, 1), (-1, -1), (1, 1)]]
for R in sets:
    dE = 6-sum(s in R for s in STEPS)
    p1, q1, t1 = rate(lat, R+[(0, 0)], 'down'); p2, q2, t2 = rate(lat, R, 'up')
    num, den = 16**per*p1*q2, 2**(dE*per)*q1*p2                     # W^(2 per) >= num/den 2^(t1-t2)
    if t1 >= t2: num <<= t1-t2
    else: den <<= t2-t1
    holds = lambda d: d**(2*per)*den <= num*10**(18*per)            # d/10^9 <= the bound
    lo, hi = 10**9, 3*10**9
    while hi-lo > 1: mid = (lo+hi)//2; lo, hi = (mid, hi) if holds(mid) else (lo, mid)
    if control or not all(k < 0 or (k == 0 and j < 0) for j, k in R) or len(set(R)) != len(R):
        print(f'REFUSED {lat}: a column of R does not come before the column 0 (the formula would give {lo//10**5/10**4:.4f})'); sys.exit(1)
    print(f'RESULT lower B {lat} columns {len(R)}: W >= {lo//10**9}.{lo%10**9:09d} | {p1}/{q1} 2^{t1} over {p2}/{q2} 2^{t2}, dE {dE}', flush=True)
