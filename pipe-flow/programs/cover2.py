"""Second cover check, written separately from assemble.py: strips are formed from all distinct ends of the Re-intervals, and the energy bound uses
lower bounds of the Bessel zeros instead: |f|^2 <= |grad f|^2/j_{m,1}^2 with j_{0,1}^2 > 5.78 and j_{m,1} > m + 1.8557 m^(1/3) (Qu and Wong 1999)."""
import sys, os, json
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).resolve().parent; logs = Path(sys.argv[1]) if len(sys.argv) > 1 else here/'logs'
def accepted(p): return {(d['id'], d['n'], *d['box']) for f in logs.glob(p+'_s*.jsonl') for d in map(json.loads, f.read_text().split('\n')[:-1]) if d['ok']}
both = accepted('p1') & accepted('p2'); S = []
for f in sorted((here/'certificates').glob('s*.jsonl')):
    for c in map(json.loads, f.read_text().split('\n')[:-1]):
        assert c['q'] >= c['p']+4 and c['kind'] == ('axi' if c['n'] == 0 else 'pipe')
        if (c['id'], c['n'], *c['box']) in both: S.append((c['n'], *map(F, c['box'])))
def free(n, a, R):
    m = max(n-1, 0); return R-a*a < (F(578, 100) if m == 0 else F(int(1000*(m+1.8557*m**(1/3))**2)-1, 1000))
ends = sorted({F(0)}|{x for s in S for x in s[3:]}); used = set(); top = F(0); holes = 0; nmax = 0
for r1, r2 in zip(ends, ends[1:]):
    n = 0
    while not free(n, F(0), r2):
        a = F(0)
        for s in sorted(t for t in S if t[0] == n and t[3] <= r1 and t[4] >= r2):
            if s[1] > a: break
            a = max(a, s[2]); used.add(s)
        if not free(n, a, r2): holes += 1; print('hole: n', n, 'alpha', float(a), 'Re', r1, r2); break
        n += 1
    if holes: break
    top = r2; nmax = max(nmax, n-1)
print('RESULT second cover check: 0 < Re <=', top, 'covered; n <=', nmax, 'by', len(used), 'boxes; holes', holes)
