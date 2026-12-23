# Theorem 3.3 is stated with a block with short numbers eps_0, sigma_0 and speaks of the solution of Theorem 3.1.  This program checks
# in exact rational arithmetic that the two runs of program 1 fit together.  usage: python uniqueness_check.py folder
# (the folder contains block_n0.txt, solution_n0.txt, block_n0_wide.txt, box_n0_wide.txt and the same for n4; written by program 1)
import sys, os
from fractions import Fraction as Q
from decimal import Decimal
DIR = sys.argv[1]
ex = lambda s: Q(float(s))    # the exact value of a double printed with 17 digits
dec = lambda s: Q(Decimal(s))
bad = 0
def ck(name, ok, extra=''):
    global bad
    bad += not ok
    print(('ok   ' if ok else 'FAIL ') + name, extra)
def rows(name): return [ln.split() for ln in open(os.path.join(DIR, name)) if ln.strip() and ln[0] != '#']
def block(name):
    r = rows(name)
    poly = {tuple(v[:3]): v[3] for v in r if v[0] in 'YF'}
    return {v[0]: [ex(q) for q in v[1:]] for v in r if v[0] not in 'YF'}, poly
# eps_0, sigma_0 of Theorem 3.3, then what the paper says on alpha: ends of the range that the wide run leaves
STATED = {0: ('0.02501', '0.0092', '2.20633', '2.20642'), 4: ('0.02501', '0.0132', '2.18886', '2.18898')}
for n in (0, 4):
    (a, pa), (b, pb) = block('block_n%d.txt' % n), block('block_n%d_wide.txt' % n)
    e0, s0 = dec(STATED[n][0]), dec(STATED[n][1])
    ck('n=%d the same alpha-hat, mu_+, mu_-, Y and F in the small and in the wide run' % n,
       pa == pb and all(a[k] == b[k] for k in ('alpha_hat', 'mu_plus', 'mu_minus', 'x_K')), '%d coefficients' % len(pa))
    ck('n=%d degrees at most 8, no constant term' % n, all(1 <= int(k[1]) + int(k[2]) <= 8 for k in pa))
    ck('n=%d block of the small run inside the block of Theorem 3.3' % n, a['eps0'][0] <= e0 and a['sigma0'][0] <= s0
       and a['r'][0] <= dec('0.003') and a['r_prime'][0] <= dec('0.0015'))
    ck('n=%d block of Theorem 3.3 inside the block of the wide run' % n, e0 <= b['eps0'][0] and s0 <= b['sigma0'][0]
       and b['r'][0] == ex('0.003') and b['r_prime'][0] == ex('0.0015'))
    ck('n=%d the solution is in the block of Theorem 3.3 at x_K' % n, 0 < a['eps_at_x_K'][0] and a['eps_at_x_K'][1] <= e0
       and max(map(abs, a['sigma_at_x_K'])) <= s0, 'eps between %.10f and %.10f' % tuple(map(float, a['eps_at_x_K'])))
    ck('n=%d control: with eps_0=0.0250 the solution is outside at x_K' % n, a['eps_at_x_K'][0] > dec('0.0250'))
    box = [(v[0], ex(v[1]), ex(v[2])) for v in rows('box_n%d_wide.txt' % n)]
    for nm, f in (('solution of the small run', 'solution_n%d.txt'), ('image under the Krawczyk operator', 'solution_n%d_wide.txt')):
        sol = [(v[0], ex(v[1]), ex(v[2])) for v in rows(f % n)]
        ck('n=%d %s inside the printed box W' % (n, nm), len(sol) == len(box) and all(p[0] == q[0] and q[1] - q[2] < p[1]
           and p[2] < q[1] + q[2] for p, q in zip(sol, box)), '%d components' % len(box))
    lo, hi = sol[0][1], sol[0][2]
    ck('n=%d alpha of the wide run between %s and %s' % (n, *STATED[n][2:]), dec(STATED[n][2]) < lo and hi < dec(STATED[n][3]))
    rel = {k: h / abs(m) for k, m, h in box}
    ck('n=%d half-widths of W: alpha below 0.0038, the others relative below 0.001' % n, box[0][2] < dec('0.0038')
       and all(h / abs(m) < Q(1, 1000) for k, m, h in box[1:]), 'alpha %.4f, c %.1e, m(x_0) %.0e, largest %.1e'
       % (float(box[0][2]), float(rel['c']), float(rel[box[2][0]]), float(max(h / abs(m) for k, m, h in box[1:]))))
print('RESULT uniqueness_check ok=%s' % (bad == 0))
sys.exit(bad != 0)
