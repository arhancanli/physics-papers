# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [SHIFT]
# SHIFT (default 1) multiplies the recoil energy Q^2 with which the mean energy loss is compared; verify.sh calls this program once with 2, and that call must fail.
import os, re, sys
D = sys.argv[1]; SH = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; bad = 0
def rd(n): return open(os.path.join(D, n + '.log')).read()
def fl(s): return [float(v) for v in re.findall(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?', s)]
def key(s, k): return float(re.search(r'(?<![\w^/|])' + re.escape(k) + r'\s*=\s*([-+\d.]+(?:e[-+]?\d+)?)', s)[1])
def ck(name, got, want, tol):
    global bad; ok = abs(got-want) <= tol; bad += not ok; print('%-66s %-12.7g paper %-12.7g %s' % (name, got, want, 'ok' if ok else 'FAILED'))
def lim(name, ok):
    global bad; bad += not ok; print('%-66s %s' % (name, 'ok' if ok else 'FAILED'))

# one electron with the quantised field (a1)
for i, a, e, p in ((1, .1, .370, 2.637), (2, .05, .0526, 2.513), (3, .025, .0129, 2.477), (4, .0125, .0033, 2.465)):
    s = rd('a1_%d' % i); lim('a1: alpha = %g, with the term p.A' % a, key(s, 'a') == a and key(s, 'absn') > 0)
    ck('one electron, alpha=%g, error' % a, key(s, 'err'), e, 6e-4 if e > .1 else 6e-5); ck('one electron, alpha=%g, |Theta|^2/alpha^4' % a, key(s, 'PTa'), p, 6e-4)
E = [key(rd('a1_%d' % i), 'err') for i in (1, 2, 3, 4)]; lim('one electron: the last two errors decrease like alpha^2', all(3 < x/y < 5 for x, y in zip(E[1:], E[2:])))
F = [key(rd('a1_%d' % i), 'err') for i in (5, 6, 7)]; lim('without the term p.A the error is smaller', all(x < y for x, y in zip(F, E)))

# hydrogen, closed formula (a2) and partial waves (a3)
for l in rd('a2').splitlines():
    if l.startswith('Q='):
        q = key(l, 'Q'); ck('hydrogen |Q|=%g, total weight' % q, key(l, 'total'), 1, 6e-6); ck('hydrogen |Q|=%g, mean / Q^2' % q, key(l, 'mean/Q^2'), SH, 6e-6)
s = rd('a3')
for l in s.splitlines():
    if l.startswith('A '):
        q = key(l, 'Q'); ck('partial waves, |Q|=%g, total weight' % q, key(l, 'total'), 1, 3e-5); ck('partial waves, |Q|=%g, mean / Q^2' % q, key(l, 'mean/Q^2'), SH, 6e-4)
ck('photoelectric density times lambda^(5/2), highest energy', fl(s.split('B lambda=1e+05:')[1].split('=')[1])[0], .211, 1e-3)
k = [l for l in s.splitlines() if l.startswith('C 17.4 keV, 90')][0]; ck('17.4 keV, 90 degrees: error of non-relativistic kinematics', key(k, 'shift/Compton-1'), 5.6e-4, 1e-5)
lim('closed law of the shift, all energies', all(abs(float(re.search(r'second term ([-+\d.e]+)', l)[1])) < 1e-12 for l in s.splitlines() if l.startswith('C ')))

# absorption and vertex state (a4)
s = rd('a4'); T = {'H 7.457': (.021, .019), 'H 17.4': (.0011, .0010), 'C 7.457': (55, 27), 'C 17.4': (2.9, 1.8), 'C, Z_eff=5.7 7.457': (43, 22), 'C, Z_eff=5.7 17.4': (2.2, 1.4)}
for n, (x, y) in T.items():
    l = [l for l in s.splitlines() if l.startswith('A ' + n + ' keV')][0]; ck('absorption/Thomson, %s keV, leading' % n, key(l, 'leading'), x, .03*x); ck('absorption/Thomson, %s keV, full' % n, key(l, 'Stobbe'), y, .03*y)
B = [[float(v) for v in re.search(r'a=([\d.e+-]+) eps=([\d.]+) K=\s*(\d+): t=0 on ([\d.]+) off [\d.]+ \(off/sqrt\(a eps\)=([\d.]+)\) \| t=6/eps on ([\d.]+)', l).groups()] for l in s.splitlines() if l.startswith('B a=')]
lim('vertex state on the shell, during the pulse, .335 to .347', len(B) == 15 and all(.3345 <= b[3] <= .3475 for b in B)); lim('vertex state on the shell, after the pulse, .473 to .492', all(.4725 <= b[5] <= .4925 for b in B))
lim('vertex state off the shell, .20 to .25 for small alpha K^4', all(.195 <= b[4] <= .255 for b in B if not (b[0] > 5e-4 and b[2] > 8)))

# hydrogen, shape of the line (b1)
s = rd('b1'); W = {4: (.00541, .0217, -.0415), 8: (.00268, .0214, -.0416), 16: (.00133, .0214, -.0417), 32: (.00067, .0213, -.0417), 64: (.00033, .0213, -.0417)}
for l in s.splitlines():
    m = re.match(r"b Q=\s*(\d+) .* Kolm ([\d.]+) Q\*Kolm ([\d.]+) .*E'-Q\^2 = ([-+\d.]+)", l)
    if m and int(m[1]) in W:
        for n, g, w, t in zip(('distance', 'distance times |Q|', 'maximum minus Q^2'), m.groups()[1:], W[int(m[1])], (6e-6, 6e-5, 6e-5)): ck('hydrogen |Q|=%s, %s' % (m[1], n), float(g), w, t)
v = [float(x) for x in re.findall(r'partial waves [\d.]+ ratio ([\d.]+)', s)]; lim('closed formula against partial waves, two points: ratio 1', len(v) == 2 and all(abs(x-1) < 2e-4 for x in v))
c = [fl(l.split(':', 1)[1].replace('i', ' ')) for l in s.splitlines() if re.match(r'd [\d.]+: ', l)]; lim('coefficient of 1/|Q| from the formula without spectral data', len(c) == 4 and all(abs(v[0]-v[-1]) < 1e-3 for v in c))

# two electrons (b2)
s = [re.search(r'mean/\(N Q\^2\) ([\d.]+)', l) for l in rd('b2_A').splitlines()]; s = [float(m[1]) for m in s if m]; lim('two electrons: mean energy loss / (N Q^2) = 1', len(s) == 3 and all(abs(v-SH) < 1e-4 for v in s))
for a, e, p, u, r in ((.1, .448, 5.258, .0232, (.869, .959, .992)), (.05, .0611, 4.994, .0238, (.911, .965, .990)), (.025, .0139, 4.923, .0236, (.926, .964, .990)), (.0125, .0035, 4.902, .0235, (.928, .965, .990))):
    s = rd('b2_B_%g' % a); ck('two electrons, alpha=%g, error' % a, float(re.search(r'err\(norm\)=([\d.]+)', s)[1]), e, 6e-4 if e > .1 else 6e-5)
    ck('two electrons, alpha=%g, |Theta|^2/alpha^4' % a, float(re.search(r'\|Theta\|\^2/a\^4=([\d.]+)', s)[1]), p, 6e-4); ck('two electrons, alpha=%g, unshifted part' % a, float(re.search(r'unshifted part ([\d.]+)', s)[1]), u, 6e-5)
    for R, g, w in zip((1, 1.5, 2), fl(s.split('R=1,1.5,2:')[1])[:3], r): ck('two electrons, alpha=%g, recoil electron within %g' % (a, R), g, w, 6e-4)
ck('two electrons, limit of |Theta|^2/alpha^4', float(re.search(r'closed prediction pi\^2/\(4K\^2\) S_tot=([\d.]+)', s)[1]), 4.894, 6e-4)

# bound of Section 10 (b3), figure
v = [float(x) for x in re.findall(r'\)\^2\)=([\d.]+)', rd('b3'))]; lim('fast electron: bound of Section 10', len(v) == 4 and max(v) <= 1.01)
v = [float(x) for x in re.findall(r'total ([\d.]+)', rd('figure'))]; lim('figure: total weight 1 at three angles', len(v) == 3 and all(abs(x-1) < 2e-4 for x in v))
print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
