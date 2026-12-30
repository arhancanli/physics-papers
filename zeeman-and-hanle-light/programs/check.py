# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [FACTOR]
# FACTOR (default 1) multiplies x in the formulas of the Hanle effect; verify.sh calls this program once with 0.5 (a formula without the factor 2 in x), and that call must fail.
import math, os, re, sys
D = sys.argv[1]; FA = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; bad = 0
def rd(n): return open(os.path.join(D, n+'.log')).read()
def ck(name, got, want, tol):
    global bad; ok = abs(got-want) <= tol; bad += not ok; print('%-62s %-12.6g paper %-10.6g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok):
    global bad; bad += not ok; print('%-62s %s' % (name, 'ok' if ok else 'FAILED'))
s = rd('a1'); lim('a1 complete', 'RESULT a1 done' in s); v = {k: float(x) for k, x in re.findall(r'(\w+)=([-\d.e+]+)', s.splitlines()[0])}
for k, w, t in (('gamma', .01951, 5e-6), ('rate', 6.27e8, 5e5), ('B1', 9.402e5, 60), ('Balpha', 6861, .5), ('fine_GHz', 10.95, .005), ('fine_T', .78, .005), ('x1_mT', 3.56, .005)): ck('number '+k, v[k], w, t)
lim('width matrix is a number', float(re.search(r'widthmatrix.* ([\d.e+-]+)', s)[1]) < 1e-12); lim('line M-M\'=+1 has the vector (1,i,0)', float(re.search(r'helicity.* ([\d.e+-]+)', s)[1]) < 1e-12)
lim('closed formula for the levels', float(re.search(r'levels:.* ([\d.e+-]+)', s)[1]) < 1e-12)
want = {'D1': {('2/3', 'pi'): 1/6, ('4/3', 'sigma'): 1/3}, 'D2': {('1/3', 'pi'): 1/6, ('1', 'sigma'): 1/4, ('5/3', 'sigma'): 1/12}}
for n in want:
    got = [t.split(',') for t in re.search(r'pattern %s: (.*)' % n, s)[1].split()]; lim('pattern %s: places, polarisations and weights' % n, len(got) == 2*len(want[n]) and all(abs(want[n].get((x.lstrip('-'), k), 9)-float(w)) < 1e-4 for x, k, w in got))
H = [(j, float(a), float(b), float(c)) for j, a, b, c in re.findall(r'hanle J=(\S+) x=([\d.]+) contrast=([\d.]+) turn_deg=(-?[\d.]+)', s)]; lim('ten Hanle cases', len(H) == 10)
for j, x, c, a in H:
    if j == '3/2': ck('Hanle J=3/2 x=%g contrast' % x, c, .6/math.sqrt(1+(FA*x)**2), 2e-4); ck('Hanle J=3/2 x=%g turn' % x, a, math.degrees(math.atan(FA*x))/2, 2e-2)
    else: lim('Hanle J=1/2 x=%g: no polarisation' % x, c < 1e-4)
for (x, c, a), (cw, aw) in zip([h[1:] for h in H if h[0] == '3/2'], ((.6, 0), (.5367, 13.28), (.4243, 22.5), (.2683, 31.72), (.1177, 39.35))): ck('  number in the text, contrast', c, cw, 1e-4); ck('  number in the text, turn', a, aw, 6e-3)
for (c, r), w in zip(re.findall(r'cone chi=([\d.]+) relative=(-?[\d.]+)', s), (-.171, -.177, -.178)): ck('cone chi=%s' % c, float(r), w, 6e-4)
s = rd('a2'); lim('a2 complete', 'RESULT a2 done' in s); A = {(float(g), int(b)): tuple(map(float, r)) for g, b, *r in re.findall(r'atom g=([\d.]+) b/Gamma=(-?\d) error=([\d.]+) ratio=([\d.]+) control=([\d.]+)', s)}
T = {.4: (.1213, .303, .908, .1277, .1369, .2752), .2828: (.0823, .291, .899, .0846, .0870, .1481), .2: (.0572, .286, .894, .0580, .0589, None)}
for g, w in T.items():
    for q, c in zip(A[g, 0], w): ck('atom g=%g b=0' % g, q, c, 6e-4)
    for b, c in zip((1, -1, 5), w[3:]):
        if c: ck('atom g=%g b=%d Gamma' % (g, b), A[g, b][0], c, 1.5e-4)
lim('error/g falls slowly with g', .8 < A[.2, 0][1]/A[.4, 0][1] < 1); lim('control (shifts left out) does not fall with g', min(A[g, 0][2] for g in T) > .8)
for (g, a, b, c, d), w in zip(re.findall(r'overlap g=([\d.]+) full=([\d.]+)\+([\d.]+)i levels=([\d.]+)\+([\d.]+)i', s), ((.190, .428, .177, .410), (.201, .417, .192, .404), (.207, .411, .200, .401))):
    for q, r in zip((a, b, c, d), w): ck('overlap g=%s' % g, float(q), r, 6e-4)
    lim('  overlap near 1/(1-ix)', abs(complex(float(c), float(d))-1/(1-2j*FA)) < .03)
s = rd('a3'); lim('a3 complete', 'RESULT a3 done' in s); B = {(float(g), float(t)): (float(e), float(q)) for g, t, e, q in re.findall(r'pulse g=([\d.]+) theta=([\d.]+) error=([\d.]+) .*quotient=([\d.]+)', s)}
for g, w in ((.4, ((.0727, 0), (.0736, 1.042), (.0790, 1.025), (.1263, .962), (.3876, .742))), (.2828, ((.0501, 0), (.0508, 1.011), (.0564, .997), (.1059, .942), (.3578, .748)))):
    for t, (e, q) in zip((0, .1, .2, .4, .8), w): ck('pulse g=%g theta=%g error' % (g, t), B[g, t][0], e, 1.5e-4); ck('pulse g=%g theta=%g probability' % (g, t), B[g, t][1], q, 6e-4)
lim('figure', 'RESULT figure done' in rd('figure'))
print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
