# usage: check_paper.py <folder with logs> [control]
# Compares every number of Table 1 of ../half-odd-infinite-chain.tex with the logs and reads the RESULT lines.
# With "control" one number of the paper is changed after reading; the comparison must then fail.
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1]; bad = []; count = 0
tex = open(os.path.join(here, '..', 'half-odd-infinite-chain.tex')).read()
if sys.argv[2:] == ['control']: assert '&12&4.270&' in tex; tex = tex.replace('&12&4.270&', '&12&4.280&')
def log(name): return open(os.path.join(logs, name + '.log')).read()
for name in ('ring_laws', 'identities'):
    t = log(name)
    if t.strip().split('\n')[-1] != 'RESULT %s: ALL OK' % name or 'BAD' in t: bad.append('%s did not end with ALL OK' % name)
laws = {}
for k, s, n, *x in re.findall(r'^(\w+)\s+S=(\S+) n=\s*(\d+) .*?\(E1-E0\)=\s*(\S+)  rms=(\S+)  ratio=(\S+)  n\*cost=\s*(\S+)$', log('ring_laws'), re.M):
    g, rms, ratio, cost = map(float, x); laws[k, float(s), int(n)] = (g, cost, rms, ratio)
names = {'Heisenberg': 'Heis', 'Majumdar--Ghosh': 'MG', 'projections': 'Proj'}; chain = spin = None; rows = 0
for k, s, n, *x in re.findall(r'^([A-Za-z-]*)&(?:\$(\\frac\d2|\d)\$)?&(\d+)&([\d.]+)&([\d.]+)&([\d.]+)&([\d.]+)\\\\', tex, re.M):
    if k: chain = names[k]
    if s: spin = int(s[-2]) / 2 if 'frac' in s else float(s)
    rows += 1
    for paper, value, digits in zip(map(float, x), laws[chain, spin, int(n)], (3, 3, 4, 3)):
        count += 1
        if abs(paper - value) > .5001 * 10 ** -digits + 5e-5: bad.append('Table 1, %s S=%g n=%s: paper %s, log %s' % (chain, spin, n, paper, value))
if rows != len(laws) or rows != 11: bad.append('table has %d rows, log %d' % (rows, len(laws)))
two = re.search(r'gap 2S=1 n=6: n\*\(E1-E0\) = (\S+)', log('identities'))      # known from a second program: ring of 6 spins 1/2
if not two or abs(float(two.group(1)) - 4.1084) > 1e-4: bad.append('gap of the ring with 6 spins 1/2')
print('%d numbers of the paper compared' % count)
for b in bad: print('  ' + b)
print('CHECK', 'FAILED' if bad else 'PASSED'); sys.exit(1 if bad else 0)
