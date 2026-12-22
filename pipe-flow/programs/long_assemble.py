"""Exact-rational assembly for long waves: do the accepted certificates cover 0 <= alpha^2 <= 1, 0 <= alpha*Re <= 10^4 for every n?
A certificate counts only if both programs accepted it on the same box and the same matrix F (hash recomputed here). Large n: Lemma "large n" of
Section 9, checked by both programs at the first n that has no boxes.
usage: python long_assemble.py      (reads certificates_long/ and logs/, or the directory given as argument instead of logs/)"""
import sys, os, json, glob, hashlib; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fractions import Fraction as Fr
import numpy as np
import long1, long2
LOGS = sys.argv[1] if len(sys.argv) > 1 else HERE+'/logs'; good = {}; total = 0
def results(p, s):
    f = f'{LOGS}/{p}_{s}.jsonl'; return {d['id']: d for d in map(json.loads, open(f))} if os.path.exists(f) else {}
for f in sorted(glob.glob(HERE+'/certificates_long/l*.jsonl')):
    s = os.path.basename(f)[:-6]; D = np.load(f[:-6]+'.npy', mmap_mode='r'); r1, r2 = results('long1', s), results('long2', s); assert D.dtype == np.dtype('<f4')
    for c in map(json.loads, open(f)):
        total += 1; h = hashlib.sha256(np.array(D[c['at']:c['at']+c['N']**2]).tobytes()).hexdigest()[:24]; i = c['id']
        if all(i in r and r[i]['ok'] is True and r[i]['F'] == h and r[i]['box'] == c['box'] and r[i]['n'] == c['n'] for r in (r1, r2)): good.setdefault(c['n'], []).append([Fr(x) for x in c['box']])
L = json.load(open(HERE+'/certificates_long/large_n.json')); K, A = Fr(L['K']), Fr(L['alpha2']); holes = 0
for n in range(L['n']):
    R = good.get(n, []); cuts = sorted({Fr(0), K} | {x for r in R for x in r[2:] if 0 <= x <= K})
    for lo, hi in zip(cuts, cuts[1:]):
        a = Fr(0)
        for r in sorted(r for r in R if r[2] <= lo and r[3] >= hi):
            if r[0] <= a: a = max(a, r[1])
        if a < A: holes += 1; print(f'HOLE n = {n}, alpha^2 from {float(a)}, alpha*Re in [{float(lo)}, {float(hi)}]'); break
big = bool(long1.analytic(L['n'], K, A, Fr(L['gamma']))) and bool(long2.analytic(L['n'], float(K)*(1+1e-12), float(A)*(1+1e-12), L['gamma']))
print('boxes per n:', ' '.join(f'{n}:{len(good.get(n, []))}' for n in range(L['n']))); print(f"n >= {L['n']}: lemma for large n with g n^2 = {L['gamma']}: {'accepted by both programs' if big else 'REFUSED'}")
print('RESULT long waves:', 'covered' if big and not holes else 'NOT COVERED', f'for every n, 0 <= alpha^2 <= {A}, 0 <= alpha*Re <= {K}:', sum(map(len, good.values())), 'of', total, 'certificates accepted by both programs')
