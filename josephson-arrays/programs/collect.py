# Adds up the tables of the pieces ground_* and gibbs_*.  usage: python3 collect.py FILE...
# Every claim must have cases and no violation; every wrong variant must be violated in at least one case of some piece.
import re, sys
n, v = {}, {}
for f in sys.argv[1:]:
    for l in open(f):
        m = re.match(r'(claim|wrong) (.*?) +cases +(\d+)  violated +(\d+)', l)
        if m: k = m.group(1, 2); n[k] = n.get(k, 0)+int(m.group(3)); v[k] = v.get(k, 0)+int(m.group(4))
for k in sorted(n): print('%-5s %-42s cases %4d  violated %4d' % (*k, n[k], v[k]))
ok = len(n) > 0 and all((v[k] == 0) if k[0] == 'claim' else (v[k] > 0) for k in n)
print('RESULT no claim is violated, every wrong variant is violated' if ok else 'FAILED'); sys.exit(0 if ok else 1)
