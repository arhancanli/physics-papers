"""Exact-rational assembly: do the accepted certificates cover every n, every alpha and every Re in (0, R]?

For each strip [R1,R2] and n = 0, 1, 2, ... the accepted boxes must cover [0,a] with a so large that the energy bound of Lemma 9 holds beyond:
(R2 - a^2) b0(n)^2 < 1, b0(n)^2 = (beta_0+gamma_0)^2 at m = max(n-1,0). A certificate counts only if BOTH programs accepted it, on the same box
and the same matrix F (hash recomputed here). Boxes are counted only after their strip is covered.
usage: python assemble.py            (reads certificates/ and logs/, or the directory given as argument instead of logs/)"""
import sys, os, json, glob, hashlib
from fractions import Fraction as Fr
from math import isqrt
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); LOGS = sys.argv[1] if len(sys.argv) > 1 else HERE+'/logs'
def b0up(n):                  # rational upper bound of (beta_0+gamma_0)^2
    m = max(n-1, 0); b, g = Fr(1, 4*(m+1)*(m+2)), Fr(1, 4*(m+2)*(m+3)); x = 4*b*g; k = 10**40
    return b+g+Fr(isqrt(x.numerator*k*k//x.denominator)+1, k)
def energy(n, a, R): return (R-a*a)*b0up(n) < 1
def results(p, s):
    f = f'{LOGS}/{p}_{s}.jsonl'; return {d['id']: d for d in map(json.loads, open(f))} if os.path.exists(f) else {}
strips = []
for f in glob.glob(HERE+'/certificates/s*.jsonl'):
    s = os.path.basename(f)[:-6]; C = [json.loads(l) for l in open(f)]; D = np.load(f[:-6]+'.npy', mmap_mode='r'); r1, r2 = results('p1', s), results('p2', s)
    R = {tuple(map(Fr, c['box'][2:])) for c in C}; assert len(R) == 1, 'one Re-interval per strip'; good = {}
    for c in C:
        h = hashlib.sha256(np.array(D[c['at']:c['at']+c['N']**2]).tobytes()).hexdigest()[:24]
        assert (c['kind'], c['n'] == 0) in (('axi', True), ('pipe', False)) and D.dtype == np.dtype('<f4')
        if all(c['id'] in r and r[c['id']]['ok'] is True and r[c['id']]['F'] == h and r[c['id']]['box'] == c['box'] and r[c['id']]['n'] == c['n'] for r in (r1, r2)):
            good.setdefault(c['n'], []).append((Fr(c['box'][0]), Fr(c['box'][1])))
    strips.append((*R.pop(), s, len(C), good, max(c['p'] for c in C)))
top = Fr(0); total = 0; stop = False
for R1, R2, s, nc, good, pmax in sorted(strips, key=lambda x: x[:2]):
    n = used = 0; amax = Fr(0); ok = R1 <= top
    while ok and not energy(n, Fr(0), R2):
        a = Fr(0)
        for x, y in sorted(good.get(n, [])):
            if x <= a: a = max(a, y); used += 1
        ok = energy(n, a, R2); amax = max(amax, a); n += 1
    if not ok: print(f'strip {s} Re [{R1},{R2}]: NOT COVERED (n = {max(n-1, 0)})'); break
    top = R2; total += used
    print(f'strip {s} Re [{R1},{R2}]: covered, n <= {n-1} by {used} certificates (alpha up to {float(amax):.2f}, largest p {pmax}), n >= {n} by the energy bound')
print(f'RESULT every n, every alpha, 0 < Re <= {top}: {total} certificates, each accepted by both programs')
