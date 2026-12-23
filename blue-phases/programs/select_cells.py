"""Floating-point choice of the fields and vertices of the region of Theorem 2(c); writes fields.json and cells.json.  No part of any proof.
The candidate files are the output of search_fields.py and are not included; field 0 came from an earlier run of the same kind and is in fields.json.
usage: select_cells.py LINE_FIELD.json:INDEX CANDIDATES.json ..."""
import sys, json, numpy as np
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from search_fields import helix, S6, B, CUB, EPS, N, MASK, field, energy
STRIPS = [('0.4', '0.5', (.98, .98)), ('0.5', '0.6', (.805, .785)), ('0.6', '0.8', (.72, .75)), ('0.8', '1', (-.14, -.17)), ('1', '1.25', (-1.4, -1.5)), ('1.25', '1.5', (-1.5, -1.5))]
def mom(T): return energy(field({tuple(k): (np.array(a) + 1j * np.array(b)) / T['den'] for k, a, b in T['modes']}), 0., 0., 1.)[3]
def window(m, r, x):
    M2, G, H, M3, M4 = m; g = lambda t: helix(t, x) - ((t * M2 + x * (r * r * G + 2 * r * H)) / 4 - S6 * M3 + M4); ts = np.linspace(-2.2, x + 1.2, 171); v = [g(t) for t in ts]; i = int(np.argmax(v))
    if v[i] <= 0: return (9., -9.)
    out = []
    for s in (-1, 1):
        a, b = ts[i], ts[i] + 3. * s
        for _ in range(30): c = (a + b) / 2; a, b = (c, b) if g(c) > 0 else (a, c)
        out.append(float(a))
    return out[0], out[1]
name, i0 = sys.argv[1].split(':'); L = json.load(open(name))[int(i0)]; L['group'] = 'P4_232'; L.pop('name', None); L.pop('kappa_design', None); L['design'] = [0.42, 'line']; used = [L]
pool = [T for f in sys.argv[2:] for T in json.load(open(f)) if len(T['modes']) > 10]; m = [mom(T) for T in pool]; r = [T['r'][0] / T['r'][1] for T in pool]; idx = {}; strips = []
for k1, k2, floor in STRIPS:
    w = [[window(m[j], r[j], float(k) ** 2) for k in (k1, k2)] for j in range(len(pool))]; ins = .002; top = None
    for j in range(len(pool)):          # best common top: largest sum of upper ends
        if w[j][0][1] > -9 and w[j][1][1] > -9 and (top is None or w[j][0][1] + w[j][1][1] > sum(top)): top = (w[j][0][1], w[j][1][1])
    cur = [float(np.floor((v - ins / 2) * 1000) / 1000) for v in top]; left, right, ff = [cur[0]], [cur[1]], []
    while cur[0] > floor[0] + 1e-9 or cur[1] > floor[1] + 1e-9:
        ok = [j for j in range(len(pool)) if all(w[j][e][1] >= cur[e] + ins / 3 and w[j][e][0] <= cur[e] - ins / 3 for e in (0, 1))]
        lo = lambda j: [max(w[j][e][0] + ins, floor[e]) for e in (0, 1)]
        if not ok: print('GAP in strip', k1, k2, 'below', cur); break
        j = min(ok, key=lambda j: sum(lo(j))); new = [float(np.ceil(v * 100 - 1e-9) / 100) if v > floor[e] else floor[e] for e, v in enumerate(lo(j))]; new = [min(a, b) for a, b in zip(new, cur)]
        if sum(new) > sum(cur) - 1e-6: print('STUCK in strip', k1, k2, 'at', cur); break
        cur = new; left.append(cur[0]); right.append(cur[1])
        if j not in idx: idx[j] = len(used); used.append(pool[j])
        ff.append(idx[j])
    f = lambda v: ('%.3f' % v); strips.append(dict(kappa=[k1, k2], fields=ff, left=list(map(f, left)), right=list(map(f, right)))); print(k1, k2, 'fields', ff, [pool[j]['design'] for j in idx if idx[j] in ff], 'left', left, 'right', right)
json.dump(used, open('fields.json', 'w'), separators=(',', ':')); json.dump(dict(line_field=0, strips=strips), open('cells.json', 'w'), indent=1); print('RESULT select', len(used), 'fields')
