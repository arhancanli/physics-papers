# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [EXPONENT]
# EXPONENT (default 4) is the power of the frequency that is tested; verify.sh calls this program once with 2, and that call must fail.
import re, sys, os
D = sys.argv[1]; EXP = float(sys.argv[2]) if len(sys.argv) > 2 else 4.0; bad = 0
def rd(n): return open(os.path.join(D, n)).read()
def num(s): return [float(v) for v in re.findall(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?', s)]
def ck(name, got, want, tol):
    global bad; ok = abs(got-want) <= tol; bad += not ok; print('%-62s %-12.7g paper %-12.7g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok): 
    global bad; bad += not ok; print('%-62s %s' % (name, 'ok' if ok else 'FAILED'))
s = rd('b2_oscillator.log'); L = [num(l.split('at w=.01,.0316,.1:')[1]) + num(l.split('slope(0.01..0.02)')[1]) for l in s.splitlines() if 'ratio at' in l]
T = [(1.00018,1.00178,1.01804,4.006,4.0008),(1.00018,1.00183,1.01850,4.006,4.0008),(1.00034,1.00341,1.03492,4.012,4.0015),(1.00199,1.02013,1.23198,4.074,4.0085)]
for g, l, t in zip(('1/137','0.1','0.6','2'), L, T):
    for n, i, u in (('w=.01',0,1e-5),('w=.032',1,1e-5),('w=.1',2,1e-5)): ck('oscillator g=%s, cross-section / law, %s' % (g, n), l[i], t[i], u)
    ck('oscillator g=%s, exponent over the decade' % g, l[3], EXP + t[3] - 4, 6e-4); ck('oscillator g=%s, exponent 0.01 to 0.02' % g, l[-1], EXP + t[4] - 4, 6e-5)
P = [num(l.split('delta(modes)')[1])[:2] for l in s.splitlines() if 'delta(modes)' in l]
lim('phase shifts of 1200 modes: 3.1e-4 at w=0.02, 1e-5 for w>=0.1', all(abs(a/b-1) < 3.1e-4 for a, b in P) and all(abs(a/b-1) < 1e-5 for a, b in (P[2],P[3],P[6],P[7])))
s = rd('b3_anharmonic.log'); R = {}
for l in s.splitlines():
    m = re.match(r'\s+g=([\d.]+) N<=(\d) ratio (.*?)\s+slope\(all\) ([\d.]+) slope\(lowest 3\) ([\d.]+)', l)
    if m: R[float(m[1]), int(m[2])] = (num(m[3]), float(m[5]))
for g, lo, hi in ((.05,.9995,.9996),(.1,.998,.9985),(.3,.986,.988),(.6,.9385,.9445)): v = R[g, 3][0]; lim('anharmonic g=%g: dressed/free between %g and %g' % (g, lo, hi), lo-5e-4 <= min(v) and max(v) <= hi+5e-4)
for g in (.05,.1,.3,.6): ck('anharmonic g=%g: exponent, lowest three frequencies' % g, R[g, 3][1], EXP + .0033, 1e-3)
ck('anharmonic g=0.6 with two photons', R[.6, 2][0][0], .887, 6e-4); ck('deviation / g^2 at g=0.1', (1-R[.1, 3][0][1])/.01, .165, 2e-3)
s = rd('b4_sum_rule.log'); C = [num(l) for l in s.splitlines() if 'sum-4' in l]
ck('two electrons: second-order terms, w=0.02', C[0][1], 4.0016265, 1e-6); ck('two electrons: second-order terms, w=0.2', C[-1][1], 4.1710701, 1e-6); ck('difference/(w^2 M), w=0.02', C[0][-1], .99987, 1.1e-5); ck('difference/(w^2 M), w=0.2', C[-1][-1], 1, 1.1e-5)
ck('hydrogen, ratio 450/700 nm', num(s.split('hydrogen ratio')[1])[0], 6.31, 6e-3); b = num(s.split('bounds of the paper')[1])[:2]; ck('lower bound', b[0], 5.5, .05); ck('upper bound', b[1], 6.8, .05)
s = rd('b1_scales.log'); part = {k: v for k, v in re.findall(r'(P1 g=0\.4, <=2 photons|CONTROL \(i\)[^\n]*)\n(.*?)(?=\n  MB|\nCONTROL|\nfree)', s, re.S)}
st = {k[:4]: [float(x) for x in re.findall(r'd_el/\(g\^2 s\) ([\d.]+)', v)] for k, v in part.items()}
for i, w in enumerate((.0174, .0047, .0006, .0001)): ck('step of the response bound / (g^2 tau), no %d' % i, st['P1 g'][i], w, 6e-5)
for i, w in enumerate((5.2, 19.6, 129, 449)): ck('the same with the coupling k^(-1/2), no %d' % i, st['CONT'][i], w, .5)
lim('control: the step shrinks with k^(1/2) and grows with k^(-1/2)', st['P1 g'][3] < st['P1 g'][0] and st['CONT'][3] > 10*st['CONT'][0])
lim('gap/cutoff >= 0.999 in b1', min(float(x) for x in re.findall(r'gap/s ([\d.]+)', part['P1 g=0.4, <=2 photons'])) >= .999)
q = [float(x) for x in re.findall(r'q_el ([\d.]+)', s.split('CONTROL')[0])]; lim('b1: norm between 1.51 and 1.61', 1.505 <= min(q) and max(q) < 1.615)
s = rd('a2_dressed.log'); B = s.split('free atom')[1:]
for t, w in zip(B, (.9497, .4974, .0179)): ck('a2: dressed/free polarisability at the lowest cutoff', num(t.strip().splitlines()[6 if 'MB' not in t.strip().splitlines()[-1] else -2])[-1], w, 6e-5)
lim('a2: gap/cutoff >= 3/4 for cutoffs <= 1/4', all(float(m[1]) >= .75 for m in re.findall(r'tau=([\d.]+) gap/tau ([\d.]+)', s) if float(m[0]) <= .25))
s = rd('a3_raman.log'); A = [[float(x) for x in re.findall(r'P/g\^4 ([\d.]+)', l)] for l in s.splitlines() if 'P/g^4' in l]
for r, w in zip(A, ((.1064,.5207),(.1094,.5185),(.1251,.5099),(.246,.4788))): ck('model I, elastic', r[0], w[0], 6e-4); ck('model I, line n=1', r[1], w[1], 6e-5)
s = rd('b5_molecule.log'); n1 = [float(x) for x in re.findall(r'line n=1:.*P/g\^4 ([\d.]+)', s)]; el = [float(x) for x in re.findall(r'free wave: ([\d.]+)', s)]; k1 = [float(x) for x in re.findall(r"mean k' ([\d.]+)", s)]
for x, w in zip(n1, (.5347, .5374)): ck('model II, line n=1', x, w, 6e-5)
for x, w in zip(el, (.1060, .1020)): ck('model II, elastic', x, w, 6e-5)
ck('model II, position of line 1', k1[0], .5030, 6e-5); ck('model II, position of line 2', k1[1], .4040, 6e-5)
a = num(rd('a3_raman.log').split('P/g^4')[1].split('formula')[1])[0]; ck('model I, elastic, formula', a, .1055, 6e-5)
ck('model I, line n=1, formula', num(rd('a3_raman.log').split('n=1: P/g^4')[1].split('formula')[1])[0], .5214, 6e-5)
ck('model II, line n=1, formula', num(s.split('P/g^4')[1].split('formula')[1])[0], .5334, 6e-5); ck('model II, elastic, formula', num(s.split('g^4, formula')[1])[0], .1073, 6e-5)
f = [float(x) for x in re.findall(r'formula line: ([\d.]+)', s)]; ck('model II, predicted position of line 1', f[0], .5029, 6e-5); ck('model II, predicted position of line 2', f[1], .4039, 6e-5)
s = rd('b3_anharmonic.log'); ck('anharmonic atom, e1', num(s.split('e1 =')[1])[0], .7, 6e-4); ck('anharmonic atom, M(0)', num(s.split('full grid')[1])[0], 3.8663, 6e-5)
ck('two electrons, M(0)', num(rd('b4_sum_rule.log').split('M(0)=')[1])[0], 4.0648, 6e-5)
print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
