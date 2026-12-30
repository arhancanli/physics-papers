# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [linear]
# With the word "linear" the best CHSH value is computed as if the circular correlation did not exist (2 sqrt2 V); verify.sh calls this once, and that call must fail.
import math, os, re, sys
D = sys.argv[1]; LIN = len(sys.argv) > 2 and sys.argv[2] == 'linear'; bad = 0
def rd(n): return open(os.path.join(D, n+'.log')).read()
def ck(name, got, want, tol):
    global bad; ok = abs(got-want) <= tol; bad += not ok; print('%-60s %-12.6g paper %-10.6g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok):
    global bad; bad += not ok; print('%-60s %s' % (name, 'ok' if ok else 'FAILED'))
s = rd('a1'); lim('a1 complete', 'RESULT a1 done' in s); lim('V is F_1 (integer polynomials)', 'integer polynomials) True' in s)
A = {float(a): list(map(float, r)) for a, *r in re.findall(r'angle=(\S+) V=(\S+) sum=(\S+) F1=(\S+) W=(\S+) sumW=(\S+) w=(\S+) sumw=(\S+) S=(\S+) off=(\S+)', s)}; lim('seven angles', len(A) == 7)
for d, (V, a, f, W, b, w, c, S, off) in A.items(): lim('angle %g: formula = sum over the cones = F_1' % d, max(abs(V-a), abs(V-f), abs(W-b)) < 2e-6 and abs(w-c) < 1e-6*w and off < 1e-12)
for d, v, S in ((10, .99985, 2.828), (30, .98757, 2.793), (32, .98397, 2.783), (45, .94000, 2.659), (60, .83273, 2.355), (90, 49/96, 1.444)): ck('V at %g degrees' % d, A[d][0], v, 6e-6); ck('S at %g degrees' % d, A[d][7], S, 6e-4)
ck('limiting cosine', float(re.search(r'limit cos=(\S+)', s)[1]), .306826, 6e-7); ck('limiting angle', float(re.search(r'degrees=(\S+)', s)[1]), 72.13, 6e-3)
for (a, v), w in zip(re.findall(r'S\((\S+?)\)=([\d.]+)', s), (2.772, 2.244, 1.832)): ck('without lens, %s degrees' % a, float(v), w, 6e-4)
s = rd('a2'); lim('a2 complete', 'RESULT a2 done' in s); B = {(n, float(a)): tuple(map(float, r)) for n, a, *r in re.findall(r'case (\S+) angle=(\S+) V=(\S+) W=(\S+) Smax=(\S+) linear=(\S+) oneside=(\S+)', s)}
T = {'j=3/2': (3/5, 1, 2.3324, 2.1604), 'both': (3/7, 1, 2.1759, 1.9675), 'j=1/2': (0, 1, 2, 1.7076), 'nospin': (1, 1, 2.8284, 2.7831), 'proton,j=3/2': (.59037, .99732, 2.3179, 2.1441), 'proton,both': (.42121, .96079, 2.0981, 1.8953), 'proton,j=1/2': (0, .86983, 1.7397, 1.4854)}
lim('seven cases', set(T) == {n for n, _ in B})
for n, (V, W, S0, S32) in T.items():
    v, w, S, l, o = B[n, .01]; ck(n+': V', v, V, 1e-5); ck(n+': W', w, W, 1e-5); r = lambda z: 2*math.sqrt(2)*z[0] if LIN else z[2]; ck(n+': S, small angle', r(B[n, .01]), S0, 6e-5); ck(n+': S, 32 degrees', r(B[n, 32.]), S32, 6e-5)
    ck(n+': linear polarisers', l, 2*math.sqrt(2)*V, 3e-4); lim('   linear polarisers on one side only: the same', abs(o-l) < 1e-3)
for n, d in (('j=3/2', 42.63), ('both', 29.52), ('nospin', 72.13), ('proton,j=3/2', 41.68), ('proton,both', 22.59)): ck('limit '+n, float(re.search(r'limit %s degrees=(\S+)' % re.escape(n), s)[1]), d, 6e-3)
dv = list(map(float, re.search(r'formulas (\S+), with proton spin \(sum over delays\) (\S+), free search (\S+)', s).groups())); lim('deviations: below 1e-13, 1e-6, 1e-4', dv[0] < 1e-13 and dv[1] < 1e-6 and dv[2] < 1e-4)
for n, w in (('j=3/2', 'V=3/5 W=1 Ssq/4=34/25'), ('both', 'V=3/7 W=1 Ssq/4=58/49'), ('j=1/2', 'V=0 W=1 Ssq/4=1'), ('nospin', 'V=1 W=1 Ssq/4=2')): lim('exact values '+n, 'exact %s %s\n' % (n, w) in s)
lim('closed forms with proton spin', '(rational numbers) True' in s)
for (p, V, S, l), w in zip(re.findall(r'beat phase/pi=(\S+) V=(\S+) Smax=(\S+) linear=(\S+)', s), ((0, 1, 2.8284), (.5, 3/7, 2.1759), (.667, 0, 2), (1, -.6, 2.3324))): ck('beat, phase %s pi: V' % p, float(V), w[1], 1e-5); ck('beat, phase %s pi: S' % p, float(S), w[2], 6e-5)
ph = list(map(float, re.search(r'phase=(\S+) window_ps=(\S+) period_ps=(\S+)', s).groups())); ck('phase for linear polarisers', ph[0], 1.1316, 1e-4); ck('window (ps)', ph[1], 16.45, 6e-3); ck('period (ps)', ph[2], 91.3, .05)
for n, e, M in (('nospin', .0993, 19), ('j=3/2', .0876, 21), ('both', .0838, 22)): z = re.search(r'partner %s eta32=(\S+) settings32=(\S+) eta90=(\S+)' % re.escape(n), s); ck('partner '+n, float(z[1]), e, 6e-5); lim('   settings per side, and 1/2 at 90 degrees', int(z[2]) == M and abs(float(z[3])-.5) < 1e-4)
s = rd('a3'); lim('a3 complete', 'RESULT a3 done' in s); C = {(k, float(g)): tuple(map(float, r)) for k, g, *r in re.findall(r'(\w+) g=(\S+) time=\S+ splitting/width=(\S+) error=(\S+) dressed=(\S+) control=(\S+)', s)}
for (k, g), w in {('degenerate', .16): (1.45, .50), ('degenerate', .1131): (1.36, .36), ('degenerate', .08): (1.17, .32), ('split', .16): (1.42, .67), ('split', .1131): (1.35, .41), ('split', .08): (1.23, .37)}.items(): ck('atom %s g=%g error/g' % (k, g), C[k, g][1], w[0], .0051); ck('   dressed', C[k, g][2], w[1], .0051)
for k, w in (('degenerate', (4.10, 5.45, 7.21)), ('split', (2.50, 3.84, 6.28))): [ck('control %s g=%g' % (k, g), C[k, g][3], v, .0051) for g, v in zip((.16, .1131, .08), w)]; lim('error/g does not grow, the control grows: '+k, C[k, .08][1] < 1.05*C[k, .16][1] and C[k, .08][3] > 1.3*C[k, .16][3])
s = rd('a4'); lim('a4 complete', 'RESULT a4 done' in s); z = list(map(float, re.search(r'widths (\S+) (\S+) Einstein (\S+) (\S+)', s).groups())); lim('widths = Einstein form', abs(z[0]-z[2]) < 1e-6 and abs(z[1]-z[3]) < 1e-6)
P = [tuple(map(float, r)) for r in re.findall(r'pair g=(\S+) probability=(\S+) loss/g2=(\S+) replacement/g=(\S+)', s)]; lim('pair: loss of order g^2, replacement of order g', len(P) == 4 and all(1.3 < p[2] < 1.45 and .6 < p[3] < .75 for p in P))
Q = [(n, float(a), float(e), float(f)) for n, a, e, f in re.findall(r'filter (\w+) alpha=(\S+) error/\(alpha log\)=(\S+) (\S+)', s)]; lim('filter for one line: error/(alpha log) below 0.23 and falling, both photons', len(Q) == 10 and all(q[2] < .23 for q in Q) and all(Q[i+2][2] < Q[i][2] for i in range(8)))
lim('figure', 'RESULT figure done' in rd('figure'))
print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
