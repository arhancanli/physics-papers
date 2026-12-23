# Compares the two proofs for the family 0 <= n <= 4 and collects the 1000 lines of the family program.
# usage: family_compare.py program2/start_family.txt logs/family_program1.txt logs/family_program2.txt
import sys, os, re, json, functools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'program2'))
import collapse_ball as cb
import collapse_family as cf
from flint import arb, ctx
cb.PREC = cf.PREC
ctx.prec = cf.PREC
S = cf.read_start(sys.argv[1])
R = {o['j']: o for o in (json.loads(l[6:]) for l in open(sys.argv[3]) if l.startswith('PIECE '))}
num = r'\[([-0-9.e]+),([-0-9.e]+)\]'
seen, ok1, over, inside, wa, wc = set(), 0, 0, 0, 0.0, 0.0
for l in open(sys.argv[2]):
    k = int(l.split()[0])
    assert k not in seen
    seen.add(k)
    n0, n1 = l.split()[1:3]
    good = float(n0) == k / 250 and float(n1) == (k + 1) / 250 and ' UNIQ ' in l and 'isolating 1' in l and 'convergence' not in l and 'cones 1' in l and ' ok=1 ' in l
    good = good and float(re.search(r'min l on steps (\S+)', l).group(1)) > 0 and float(re.search(r'dlnx on steps (\S+)', l).group(1)) < 0
    ok1 += good
    a = [arb(x) for x in re.search(' alpha ' + num, l).groups()]
    c = [arb(x) for x in re.search(' c ' + num, l).groups()]
    if k // 10 not in R: continue
    # program 2: al = A(t)+aa*p1, c = C(t,p1)+cc*p2 for the t of this interval of n and the p of the solutions
    o, r = S[k // 10], R[k // 10]
    t0 = ((arb(2 * k + 1) / 500 - cf.node(k // 10)) * cf.TAU / cf.HW)
    t = t0 + arb(0, (arb(1) / 500 * cf.TAU / cf.HW).upper())
    hor = lambda L: functools.reduce(lambda s, x: s * t + x, reversed(L), arb(0))  # Horner's rule
    p1, p2 = arb(0, arb(r['P'][0]).upper()), arb(0, arb(r['P'][1]).upper())
    al = hor([o['A'][i] for i in range(cf.D + 1)]) + o['aa'] * p1
    cc = arb(0)
    for i in range(cf.D // cf.WT[0], -1, -1): cc = cc * p1 + hor([o['C'].get((i, m), arb(0)) for m in range(cf.D + 1)])
    cc = cc + o['cc'] * p2
    ov = al.lower() <= a[1] and al.upper() >= a[0] and cc.lower() <= c[1] and cc.upper() >= c[0]
    over += bool(ov)
    inside += bool(al.lower() > a[0] and al.upper() < a[1] and cc.lower() > c[0] and cc.upper() < c[1])
    wa, wc = max(wa, float(a[1] - a[0])), max(wc, float(al.upper() - al.lower()))
print('family program: %d of 1000 intervals of n with every test passed' % ok1)
print('enclosures of al and of c by the two programs overlap on %d of 1000 intervals; those of program 2 lie inside the others on %d' % (over, inside))
print('largest width in al on an interval of length 1/250: family program %.2g, program 2 %.2g' % (wa, wc))
good = seen == set(range(1000)) and ok1 == 1000 and over == 1000
print('RESULT family_compare ok=%s' % good)
sys.exit(0 if good else 4)
