"""Second cover check for long waves, written separately from long_assemble.py. The rectangle [0,1] x [0,10^4] is cut into cells by the ends of all
boxes of one n; every cell must lie inside one accepted box. Large n: the lemma of Section 9 with the cruder constant |f|^2 <= |grad f|^2/(2m)
(second value of Lemma 6 at q = 0) for both d and mu, in exact rational arithmetic with square roots rounded up.
usage: python long_cover2.py [directory of the logs]"""
import sys, json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
here = Path(__file__).resolve().parent; logs = Path(sys.argv[1]) if len(sys.argv) > 1 else here/'logs'; K = F(10000); one = F(1)
def lines(f): return [json.loads(x) for x in f.read_text().splitlines() if x]
def yes(p): return {(d['id'], d['n'], tuple(d['box']), d['F']) for f in logs.glob(p+'_l*.jsonl') for d in lines(f) if d['ok'] is True}
B = {}
for _, n, b, _ in yes('long1') & yes('long2'): B.setdefault(n, set()).add(tuple(map(F, b)))
listed = {(c['id'], c['n'], tuple(c['box'])) for f in (here/'certificates_long').glob('l*.jsonl') for c in lines(f) if c['q'] >= c['p']+6}; cells = holes = n = 0
def rootup(x): k = 10**20; return F(isqrt(x.numerator*k*k//x.denominator)+1, k)        # rational upper bound of sqrt(x)
def large(n, g):              # k bd^2/n + kappa^2 < 1 with g = gamma/n^2, A = 1, k = K; decreasing in n
    if n < 2: return False
    s = rootup(g); si = 1/(g/s); bd = rootup(F(1, 2*(n-1)))              # g/s <= sqrt(g), so si >= 1/sqrt(g)
    return K/(2*n*(n-1))+((1+(g+1)/n**2)*si+K*s*bd/n)**2/(2*n) < 1
gam = F(3, 32)
while not large(n, gam):
    S = B.get(n, set()); xs = sorted({F(0), one} | {min(x, one) for b in S for x in b[:2]}); ks = sorted({F(0), K} | {min(x, K) for b in S for x in b[2:]})
    for a, b in zip(xs, xs[1:]):
        for c, d in zip(ks, ks[1:]):
            cells += 1
            if not any(t[0] <= a and b <= t[1] and t[2] <= c and d <= t[3] for t in S): holes += 1; print('hole: n', n, 'alpha^2', a, b, 'alpha*Re', c, d)
    n += 1
    if holes > 5 or n > 400: break
same = {(i, m, b) for i, m, b, _ in yes('long1')} == listed
if holes: print('RESULT long waves, second cover check: NOT COVERED, checked n <=', n-1, '; cells', cells, 'holes', holes); sys.exit(1)
print('RESULT long waves, second cover check: n <=', n-1, 'by', sum(map(len, B.values())), 'boxes,', cells, 'cells, holes', holes, '; n >=', n, 'by the lemma for large n; list of boxes complete:', same)
