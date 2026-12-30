# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [FACTOR]
# FACTOR (default 1) multiplies the right side of the closed inequality of Theorem 1; verify.sh calls this program once with 0.5, and that call must fail.
import os, re, sys
D = sys.argv[1]; FA = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; bad = 0
def rd(n): return open(os.path.join(D, n + '.log')).read()
def ck(name, got, want, tol):
    global bad; ok = abs(got-want) <= tol; bad += not ok; print('%-70s %-12.6g paper %-10.6g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok):
    global bad; bad += not ok; print('%-70s %s' % (name, 'ok' if ok else 'FAILED'))
def mc(n):
    s = rd(n); h = re.match(r'd=(\d) L=(\d+) n=(\d+) T=([\d.]+) Q=([\d.]+) g=([\d.]+)', s); v = {k: (float(a), float(b)) for k, a, b in re.findall(r'(\w+)=([-\d.e]+)\+-([\d.e+-]+)', s)}
    v['par'] = tuple(float(x) for x in h.groups()); v['cos'] = float(re.search(r'cosbound=([-\d.e]+)', s)[1]); v['har'] = {k: float(a) for k, a in re.findall(r'(\w+)=([-\d.e]+)', s.split('harmonic:')[1])}
    lim(n+': run valid', 'RESULT done' in s); return v
# Monte Carlo. New runs with the same seeds may differ in the last digits on other machines, so statistical tolerances are used.
Ts = (0.1, 0.25, 0.5, 1, 2, 4); R = {}
for L in (8, 12):
    for T in Ts:
        v = R[L, T] = mc('a1_L%d_T%g' % (L, T)); lim('  parameters', v['par'] == (3, L, {.1: 32, .25: 16, .5: 8}.get(T, 4), T, 1.5, 1))
        lim('  proved lower bound of the height', v['csq'][0] >= v['cos']-4*v['csq'][1]); lim('  width equal to the motionless one up to 0.75 (L=8) or 0.42 (L=12) per cent', 0 <= v['width'][0]-1 <= (.0077 if L == 8 else .0043))
R[4, .5], R[6, .5], R[16, .5] = (mc('a1_L%d_T0.5' % L) for L in (4, 6, 16)); H, SQ, CH = mc('a1_harmonic'), mc('a1_square'), mc('a1_chain')
ck('height, L=12, T=0.1', R[12, .1]['height'][0], .706, .0015); ck('height, L=12, T=4', R[12, 4]['height'][0], .415, .003)
for L in (8, 12): h = [R[L, T]['height'][0] for T in Ts]; f = [R[L, T]['foot'][0] for T in Ts]; lim('height falls and foot grows with T, L=%d' % L, all(a > b for a, b in zip(h, h[1:])) and all(a < b+.03 for a, b in zip(f, f[1:])))
for L, c, x, w, u in ((4, .7109, 9.9e-4, 6.7e-3, .624), (6, .7010, 3.4e-4, 2.8e-3, .648), (8, .6961, 1.5e-4, 1.7e-3, .617), (12, .6917, 5.2e-5, 8.5e-4, .624), (16, .6896, 2.3e-5, 5.8e-4, .657)):
    v = R[L, .5]; ck('L=%d: |c|^2' % L, v['csq'][0], c, 4*v['csq'][1]+6e-5); ck('L=%d: excess at the centre' % L, v['height'][0]/v['csq'][0]-1, x, .06*x); ck('L=%d: excess of the width' % L, v['width'][0]-1, w, 5*v['width'][1]+6e-5); ck('L=%d: largest S/(right side)' % L, v['up'][0], u, 4*v['up'][1]+6e-4)
A = list(R.values())+[H, SQ, CH]; lim('closed inequality in all runs', all(v['up'][0] < FA for v in A)); lim('ratio at most 0.71 in the anharmonic cubes', max(v['up'][0] for v in R.values()) < .725); lim('lower bound of the foot within 4 errors and 5 per cent', all(v['lo'][0] > .95-4*v['lo'][1] for v in A))
for k in ('csq', 'height', 'width', 'foot'): ck('harmonic control: '+k, H[k][0], H['har'][k], 4*H[k][1])
lim('chain: |c|^2 below 0.05', CH['csq'][0] < .05)
# ring of three atoms
v = {k: float(a) for k, a in re.findall(r'(\w+)=([-\d.e]+)', rd('a2'))}; ck('ring: cases', v['cases'], 72, 0); ck('ring: smallest (right side)/S', FA*v['upper'], 1.0175, 6e-5); lim('ring: closed inequality', FA*v['upper'] >= 1)
ck('ring: smallest S/(lower bound)', v['lower'], 1.0172, 6e-5); ck('ring: |c|-cos', v['cosdiff'], 3.6e-4, 6e-6); lim('ring: upper bound of |c|^2, sum rule, grid', v['dwdiff'] > 0 and v['sumrule'] < 1e-10 and v['gridedge'] < 1e-6)
# harmonic blocks
W = {}
for l in rd('a3').splitlines():
    m = re.match(r'd=(\d) T=([\d.]+) L=(\d+) csq=([-\d.e+]+) height=([-\d.e+]+) widthL=([-\d.e+na]+)', l)
    if m: W[int(m[1]), int(m[3]), float(m[2])] = (float(m[6]), float(m[5]))
for (d, L), row in {(3, 16): (5.578, .600, 5.581, .577, 5.587, .493, 5.627, .112), (3, 48): (5.568, .599, 5.569, .570, 5.571, .482, 5.582, .102), (2, 16): (5.616, .508, 5.678, .427, 5.792, .283, 9.09, .018), (2, 64): (5.576, .491, 5.657, .332, 5.766, .171, 8.65, .0024),
                    (2, 256): (5.568, .487, 5.655, .259, 5.763, .104, 8.50, .0003), (1, 64): (6.458, .231, 74.2, .048, 173, .029), (1, 1024): (6.464, .086, 1325, .003, 2923, .002)}.items():
    for i, T in enumerate((0., .5, 1., 4.)[:len(row)//2]):
        w, h = W[d, L, T]; ck('harmonic d=%d L=%d T=%g width times L' % (d, L, T), w, row[2*i], .6 if row[2*i] > 100 else .06 if row[2*i] > 20 else 6e-3 if row[2*i] > 8 else 6e-4); ck('harmonic d=%d L=%d T=%g height' % (d, L, T), h, row[2*i+1], 6e-4 if row[2*i+1] > .01 or d == 1 else 6e-5)
lim('d=3: width times L tends to 5.566 at every T', all(abs(W[3, 48, T][0]-5.566) < .02 for T in (0., .5, 1., 4.))); lim('d=1, T>0: no half maximum at T=4', all(W[1, L, 4.][0] != W[1, L, 4.][0] for L in (64, 1024)))
import math; ck('d=2, T=1: exponent of the height', math.log(W[2, 64, 1.][1]/W[2, 256, 1.][1])/math.log(4), .358, 3e-3)
# clamped block
s = rd('a4'); g = {int(a): float(b) for a, b in re.findall(r'part1 L=(\d+) .*spread=([\d.]+)', s)}
for L, w in ((4, .0054), (8, .0078), (12, .0083), (16, .0080), (32, .0066), (64, .0050), (96, .0041)): ck('clamped cube, spread, L=%d' % L, g[L], w, 6e-5)
z = [[float(x) for x in l.split(':')[1].split()] for l in s.splitlines() if l.startswith('part2')]; lim('two blocks: 2^j times mean of |psi|^2 at most 0.0044 (statistical 15 per cent), last layer below the first', len(z) == 4 and max(map(max, z)) < .0051 and all(a[-1] < a[0] for a in z))
lim('two blocks: first layer largest', all(max(a) == a[0] for a in z))
for T, w in (('0', -.02), ('5', -.17)): ck('single atom, T=%s: smallest mean amplitude' % T, float(re.search(r'single n=360 T=%s smallest=([-\d.]+)' % T, rd('a5'))[1]), w, .005)
# lemmas of the appendix, numbers of Section A.3
s = rd('b1'); m = re.search(r'A cases=(\d+) duhamel=([\d.]+) square=([\d.]+)', s); lim('current lemma', int(m[1]) == 72 and abs(float(m[2])-1) < 1e-6 and float(m[3]) > 1)
b = [[float(x) for x in l.split(': ')[1].split()] for l in s.splitlines() if l.startswith('B K')]; ck('sphere lemma, largest', max(map(max, b)), 5.9, .06); ck('sphere lemma, smallest', min(map(min, b)), 1.8, .06); lim('sphere lemma: falls with L', all(all(x > y for x, y in zip(r, r[1:])) for r in b))
f = lambda k: [float(x) for x in re.search(k+r' .*?: ([\d. ]+)', s)[1].split()]; lem, con = f('C lemma'), f('C control')
for n, x, y, a, c in zip((1, 4, 16, 64, 256), lem, con, (1, 1.32, 1.61, 1.80, 1.90), (1.7, 2.8, 4.6, 8.3, 16.2)): ck('counting lemma, N=%d' % n, x, a, 6e-3); ck('counting lemma, control, N=%d' % n, y, c, .06)
lim('counting lemma bounded, control grows', lem[-1] < 2 and con[-1] > 5*con[0])
v = f('D per atom'); [ck('bound of Theorem 4 per atom, N=%d' % n, v[i], w, 6e-3 if w < 1 else .06) for n, i, w in ((1, 0, .47), (2, 1, .74), (4, 3, 1.8), (6, 4, 3.7))]
v = [float(x) for x in re.search(r'D spot N=1000 .*?: ([-\d.e ]+)', s)[1].split()]; ck('N=1000: alpha at which the error equals the spot', v[0], 4e-9, 3e-10); ck('N=1000: alpha for 1 per cent', v[2], 1e-12, 1e-13)
m = re.search(r'helium 7.46 keV ([\d.]+) neon 17.4 keV ([\d.]+)', s); ck('absorption, helium', float(m[1]), .7, .03); ck('absorption, neon', float(m[2]), 22, .3)
lim('figure', 'RESULT figure done' in rd('figure'))
print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
