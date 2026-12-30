# Compares stored or new outputs with the numbers printed in the paper.   usage: check.py LOGDIR [FACTOR]
# FACTOR (default 1) multiplies the Auger rate that is used in the formula for the shares; verify.sh calls this program once with 0.5, and that call must fail.
import math, os, re, sys
D = sys.argv[1]; FA = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; bad = 0; num = 0
def rd(n): return open(os.path.join(D, n + '.log')).read()
def ck(name, got, want, tol):
    global bad, num; ok = abs(got-want) <= tol; bad += not ok; num += 1; print('%-78s %-12.6g paper %-10.6g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok):
    global bad, num; bad += not ok; num += 1; print('%-78s %s' % (name, 'ok' if ok else 'FAILED'))
for n in ('a1', 'a2', 'b1', 'b2_main', 'b2_controls', 'b2_soft', 'b3', 'figure'): lim(n+': run complete', re.search(r'^RESULT .*done\s*$', rd(n), re.M) is not None)
# Table 1: two programs
def tab(n): return [tuple(float(x) for x in m) for m in re.findall(r'N3 w=([\d.]+) .*?GA=(\S+) GX=(\S+)', rd(n))]
T1 = [(.53146, 3.716e-3, 3.828e-3, .9709, 39.8), (.54647, 0, 0, None, None), (.60412, 1.385e-4, 7.032e-2, .00197, 8.4), (.61552, 0, 0, None, None), (.62544, 2.807e-3, 7.717e-3, .3637, 31.1), (.65368, 4.519e-3, 3.902e-2, .1158, 23.4), (.66673, 0, 1.171e-1, 0, 0), (.70206, 6.555e-4, 3.519e-2, .0186, 14.8)]
A, B = tab('a1'), tab('a2'); lim('eight terms in both programs', len(A) == len(B) == 8)
for a, b, p in zip(A, B, T1):
    ck('w', a[0], p[0], 6e-6); ck('  Auger rate', a[1], p[1], 6e-4*p[1]+1e-12); ck('  X-ray rate', a[2], p[2], 6e-4*p[2]+1e-12)
    lim('  second program agrees up to one part in a thousand', abs(a[1]-b[1]) <= 1.05e-3*a[1]+1e-12 and abs(a[2]-b[2]) <= 1e-3*a[2]+1e-12 and abs(a[0]-b[0]) < 5e-5)
    if p[3] is not None: ck('  theta*', a[1]/a[2], p[3], 6e-5 if p[3] > .01 else 6e-6); ck('  Z*', (a[1]/a[2])**.25*137.036**.75, p[4], .06)
s = rd('a2'); lim('identities of Section 7.1', all(float(x) < 1e-25 for x in re.search(r'identities: (.*)', s)[1].split())); lim('direct integral equals the formula', float(re.search(r'formula (\S+)', s)[1]) < 1e-25)
ck('R_1', float(re.search(r'R1 = (\S+)', s)[1]), .0734447857, 1e-10); ck('theta* of 2D', float(re.search(r'theta\* = (\S+)', s)[1]), .115817, 6e-7); ck("theta* as printed in (1.12)", int(float(re.search(r"theta\* = (\S+)", s)[1])*1e6)/1e6, .115816, 1e-9)
E1, E2 = math.exp(-2*math.sqrt(2)*math.atan(math.sqrt(2))), math.exp(-2*math.sqrt(2)*math.atan(1/(2*math.sqrt(2)))); ck('R_1 from (1.12)', 128*math.sqrt(2)/19683*(216*E1-17*E2)/math.sqrt(1-math.exp(-2*math.sqrt(2)*math.pi)), .0734447857, 1e-10)
# program 1: the shares are computed again here, with FA
W = {}
for b in re.split(r'(?=^lam=)', rd('b1'), flags=re.M)[1:]:
    h = re.match(r'lam=([\d.]+) dim=\d+ Gamma_A=([\d.]+) theta\*Gamma_R=([\d.]+)', b); la, ga, gx = float(h[1]), FA*float(h[2]), float(h[3]); G = ga+gx; W[la] = 0
    for t, st, el, ph in re.findall(r't=([\d.]+) \| stays ([\d.]+) .*?out ([\d.]+) .*?photon ([\d.]+)', b):
        d = 1-math.exp(-G*float(t)); W[la] = max(W[la], abs(float(st)-1+d), abs(float(el)-ga/G*d), abs(float(ph)-gx/G*d))
for la, w in ((.2, .283), (.1, .125), (.05, .057), (.025, .026)): ck('program 1, largest deviation, lambda = %g' % la, W[la], w, 1.2e-3)
# program 2
M = [tuple(float(x) for x in m) for m in re.findall(r'MAIN +lam=([\d.]+) .*? stays ([\d.]+) .*?electron ([\d.]+) .*?X-ray ([\d.]+) .*?full width ([\d.]+), own rate only \(C2\) ([\d.]+)', rd('b2_main'))]
g = re.search(r'Gamma_A=([\d.]+) Gamma_R=([\d.]+)', rd('b2_main')); ga0, gx = float(g[1]), .8*float(g[2]); ck('program 2: Auger rate', ga0, .336, 6e-4); ck('program 2: X-ray rate', gx, .382, 6e-4); ga = FA*ga0; G = ga+gx; d = 1-math.exp(-2*G)
for m, w, l1, own in zip(M, (.169, .073, .031, .0145), (.377, .178, .081, .037), (.671, .490, .397, .365)):
    ck('program 2, largest deviation, lambda = %g' % m[0], max(abs(m[1]-1+d), abs(m[2]-ga/G*d), abs(m[3]-gx/G*d)), w, 7e-4); ck('  line with full width', m[4], l1, 6e-4); ck('  control: own rate as width', m[5], own, 6e-4)
c = rd('b2_controls')
for tag, v in (('C1 half Gamma_A', (.182, .170, .162)), ('C3 level on shell', (.176, .201, .128))):
    for x, w in zip(re.findall(re.escape(tag)+r'.*?dev ([\d.]+)', c), v): ck('  control '+tag, float(x), w, 7e-4)
lim('controls do not decrease like lambda', all(float(x) > .12 for x in re.findall(r'dev ([\d.]+)', c)))
q = re.findall(r'change electron ([-+\d.]+) .*?electron\) ([\d.]+)  log\(4/lam\^2\) ([\d.]+)', rd('b2_soft')); lim('soft part: six comparisons', len(q) == 6)
for (a, b, l), (x, y, z) in zip(q, ((-.0012, .62, 4.6), (-.0005, .97, 6.0), (-.0002, 1.07, 7.0), (-.028, None, 4.6), (-.039, None, 6.0), (-.034, None, 7.0))):
    ck('soft light: change of the electron probability', float(a), x, 6e-5 if y else 6e-4); ck('  logarithm', float(l), z, .051)
    if y: ck('  weight/(lambda^2 x electron)', float(b), y, .0051)
# program 3
r = rd('b3'); blk = r[r.index('theta=0.1158'):r.index('theta=0.0300')]
for z, w in (('10', .099), ('23.37', .041), ('50', .019), ('100', .0094), ('300', .0031), ('1000', .0009)):
    m = re.search(r'1/lam=%s +.*?interiors\): (\S+) (\S+) (\S+) (\S+)' % re.escape(z), blk); ck('program 3, share of X-rays minus 1/2, 1/lambda = '+z, float(m[1])+.5-1/(1+FA), w, .0006 if w > .01 else .00006)
    if z == '23.37': lim('  other interactions .08 to .22', all(.08 <= float(x) < .22 for x in m.groups()[1:]))
lim('program 3: controls fail as they must', all(x in r for x in ('FAILS by 0.500', 'FAILS by -0.500', "(hypothesis 'own rate' = 1 FAILS)", 'formula FAILS')) and abs(float(re.search(r'OWN rate ([\d.]+)', r)[1])-2) < .02)
print('RESULT %s: %d comparisons, %d failed' % ('OK' if bad == 0 else 'FAILED', num, bad)); sys.exit(bad != 0)
