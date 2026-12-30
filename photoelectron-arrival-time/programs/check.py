# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [TAU] [LOG] [WINDOW]
# TAU and LOG (default 1) multiply the phase term and the Coulomb logarithm in the formula; WINDOW (default 0.015) is the coefficient of the second term in (1.5).
# verify.sh calls this program with TAU = 0, with LOG = 0 and with WINDOW = 0.014, and these calls must fail.
import os, re, sys
D = sys.argv[1]; TA, LO, CW = [float(x) for x in (sys.argv[2:]+['1', '1', '0.015'][len(sys.argv)-2:])]; bad = 0
def rd(n): return open(os.path.join(D, n+'.log')).read()
def ck(name, got, want, tol):
    global bad; ok = abs(got-want) <= tol; bad += not ok; print('%-66s %-12.6g paper %-10.6g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok):
    global bad; bad += not ok; print('%-66s %s' % (name, 'ok' if ok else 'FAILED'))
def num(pat, s): return [float(x) for x in re.search(pat, s).groups()]
F = r'(-?[\d.]+(?:e[+-]?\d+)?)'
s = rd('a1'); lim('a1 complete, 20 closed formulas', 'RESULT a1 done' in s and s.count(' ok\n') == 20 and 'BAD' not in s)
v = {float(e): (float(a), float(b), float(c)) for e, a, b, c in re.findall(r'delay E=(\S+) tau_as=(\S+) derivative=(\S+) minus_kepler=(\S+)', s)}
for e, a, b in ((10, 24.77, 18.86), (20, 7.40, 10.02), (30, 3.75, 6.67), (40, 2.34, 4.93), (60, 1.22, 3.16), (80, .77, 2.28), (100, .55, 1.76)): ck('delay at %g eV' % e, v[e][0], a, .005); ck('  derivative of the phase', v[e][1], a, .005); ck('  against the classical flight', v[e][2], b, .005)
for e, a in ((24.5, 5.25), (40.8, 2.27), (57.1, 1.32)): ck('delay at %g eV' % e, v[e][0], a, .005)
ck('logarithmic term, 20 eV, R=100', num(r'logterm .*as=(\S+)', s)[0], -61, .1)
for n, w, t in (('share', .59, .001), ('mean_eV', 40.7, .05), ('sd_eV', 1.85, .005), ('line_sd_eV', 3.13, .005), ('1m_ns', 264.5, .1), ('spread_ns', 6.0, .05), ('fwhm_as', 250, .5)): ck('counted electrons: '+n, num(r'(?<![a-z_])%s=%s' % (n, F), s)[0], w, t)
a, b = num(r'10cm %s, 1m %s' % (F, F), s); ck('one attosecond / flight, 10 cm', a, 3.8e-11, 5e-13); ck('one attosecond / flight, 1 m', b, 3.8e-12, 5e-14); ck('relativity at 1 m (as)', num(r'relativity 1m as=%s' % F, s)[0], 1.6e7, 5e5)
s = rd('a2'); lim('a2 complete', 'RESULT a2 done' in s); W = {(0, 30): (17.3589, 17.3584), (0, 60): (35.2702, 35.2696), (1, 40): (46.023, 46.019), (-1, 40): (31.671, 31.659)}
for B, R, T, f, l, t, c in [map(float, x) for x in re.findall(r'packet B=(\S+) R=(\S+) T=(\S+) flight=(\S+) log=(\S+) tau=(\S+) core=(\S+)', s)]:
    ck('packet B=%g R=%g' % (B, R), T, W[B, R][0], 2e-3); ck('  sum of the terms', f+LO*l+TA*t+c, W[B, R][1], 2e-3); lim('  packet and formula agree to 0.02', abs(T-(f+LO*l+TA*t+c)) < .02)
s = rd('a3'); lim('a3 complete', 'RESULT a3 done' in s); a, b = num(r'norm_a=%s norm_da=%s' % (F, F), s); ck('|a|/lambda', a, .55947, 5e-6); ck("|a'|/lambda", b, 4.1164, 6e-5)
e, c = num(r'eps2=%s c3=%s' % (F, F), s); lim('eps_2 <= 2.20e-5', e <= 2.2e-5); lim('c_3 <= 262.5', c <= 262.5); d, o, q = num(r"delta/lambda=%s of which oscillating parts=%s, <a,osc a>/lambda\^2=%s" % (F, F, F), s); lim('tails: delta <= 1e-7, <a,osc a> <= 1e-8', d <= 1e-7 and q <= 1e-8)
B = {(float(i), float(r)): float(x) for i, r, x in re.findall(r'bound I8=(\S+) R=(\S+) .* sum=(\S+)', s)}; lim('six bounds', len(B) == 6)
for (i, r), x in B.items(): lim('bound I8=%g R=%g m: %.4g <= right side of (1.5)' % (i, r, x), x <= 2e-4*i+CW*i*i*r+1e-4)
for k, w in (((1, .1), .0016), ((1, 1), .0147), ((10, .1), .146), ((10, 1), 1.45)): lim('bound I8=%g R=%g: %.5g is at most the printed %.4g (rounded up)' % (k+(B[k], w)), B[k] <= w <= 1.02*B[k])
lim('(1.5) on all cells of the intensity', 'inequality (1.5): cells that fail=0' in s); lim('0.014 instead of 0.015 fails', int(num(r'control.*fail=(\d+)', s)[0]) > 0)
s = rd('a4'); lim('a4 complete', 'RESULT a4 done' in s); A = num(r'norm_a=%s norm_da=%s eps2=%s c3=%s' % (F, F, F, F), s)
for n, x, w, t in zip(('|a|', "|a'|", 'eps_2', 'c_3'), A, (.55947, 4.1163, 2.156e-5, 255.1), (1e-5, 2e-4, 1e-8, .1)): ck('second program: '+n, x, w, t)
lim('second program below the bounds', A[2] < e and A[3] < c)
s = rd('a5'); lim('a5 complete', 'RESULT a5 done' in s); r = [num(r'identity R=%d V=\S+ osc=%s rest=%s without_osc=\S+ wrong_sign=%s' % (R, F, F, F), s) for R in (400, 1600)]
for (x, y, z), w in zip(r, (1.5e-4, 3.8e-5)): ck('identity (4.4): oscillating term', x, .0910, 5e-5); ck('  rest', y, w, 3e-6); ck('  with the wrong sign', z, .182, 2e-4)
s = rd('a6'); lim('a6 complete', 'RESULT a6 done' in s); r = [[float(q) for q in x] for x in re.findall(r'full lambda=(\S+) R=(\S+) b/lambda\^3=(\S+) shift/lambda\^2=(\S+) bound/lambda\^2=(\S+) reference_moves/lambda\^2=(\S+)', s)]; lim('six runs', len(r) == 6)
for l, R, b, h, u, m in r: ck('full equation lambda=%g R=%g: remainder' % (l, R), b, .127, 8e-4); ck('  shift/lambda^2', h, {120: -.463, 200: -.505}[R], 2e-3); lim('  below the bound (%.3g < %.3g)' % (abs(h), u), abs(h) < u); ck('  the reference moves', m/R, -8.6e-4, 3e-5)
s = rd('a7'); lim('a7 complete', 'RESULT a7 done' in s); c, h, q, m = num(r'coulomb=%s half_scattering=%s q_R=%s mean_energy=%s' % (F, F, F, F), s); T, M = num(r'packet2 T=%s mean_energy=%s' % (F, F), s)
ck('two electrons: packet', T, 19.1737, 2e-3); ck('  boxes', c+TA*h+q, 19.1738, 2e-3); ck('  half scattering', h, .1326, 1e-3); lim('  they agree to 0.003', abs(T-c-TA*h-q) < 3e-3); ck('  mean energies', M, m, 1e-4)
lim('figure', 'RESULT figure done' in rd('figure')); print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
