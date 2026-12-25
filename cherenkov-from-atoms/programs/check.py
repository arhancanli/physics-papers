# Compares the logs with the statements and numbers of the paper.   usage: check.py FOLDER [control]
# With "control" the formula of Frank and Tamm is multiplied by the local-field factor ((n^2+2)/3)^2: the comparison must fail.
import re, sys
from math import pi
D, control = sys.argv[1], 'control' in sys.argv; bad = 0
def rd(n): return open('%s/%s.log' % (D, n)).read()
def ok(name, cond, info=''):
    global bad; bad += not cond; print(('ok     ' if cond else 'FAILED ')+name+('   '+info if info else ''))
F = lambda s: float(s)
t = rd('a1_static')
ok('second derivative of T_E <= 4.60', F(re.search(r'certified <= (\S+)', t).group(1)) <= 4.60)
ok('static matrix <= 5.45 for |K| >= 1/2', 'largest eigenvalue of M(K,0) <= 5.45' in t); ok('static matrix for |K| <= 1/2', F(re.search(r'\|K\|<=0.5: <= (\S+?);', t).group(1)) <= 4.77)
ok('c(K)-4 pi/K^2 <= -1.88', F(re.search(r'over the zone <= (\S+)', t).group(1)) <= -1.88); ok('line lattice, |1-S| <= 0.44', F(re.search(r'\|1-S\| <= (\S+)', t).group(1)) <= .44)
U = {.5: .84, .4: 1.22, .3: 1.62, .2: 2.03, .1: 2.49, .05: 2.81}; Pp = {.5: 5.18, .4: 6.59, .3: 8.89, .2: 11.02, .1: 14.86, .05: 18.68}
R = re.findall(r'r0=(\S+): u2=(\S+) .*?p=(\S+)', rd('a2_constants')); ok('table of u_2 and p', len(R) == 6 and all(F(u) <= U[F(r)]+5e-4 and F(p) <= Pp[F(r)] for r, u, p in R))
m = re.search(r'(\d+) cases, violations (\d+), largest \|error\|/bound (\S+),', rd('a3_bound_check')); ok('Theorem D, random cases', int(m.group(1)) >= 20 and m.group(2) == '0', m.group(0))
I = dict(re.findall(r"^(.{28}) max (\S+)$", rd('a4_inequalities'), re.M)); I = {k.strip(): F(v) for k, v in I.items()}
ok('inequalities', all(v <= 1 for k, v in I.items()) and I['Woodbury identity'] < 1e-10 and I['evenness of C'] < 1e-7, 'largest %.3f' % max(I.values()))
t = rd('a6_threshold'); ok('threshold, both sides', len(re.findall(r'-1e-03: 0.000e\+00', t)) == 4 and not re.findall(r'\+1e-03: 0.000e\+00', t))
W = [tuple(map(F, x)) for x in re.findall(r'v=(\S+) w0=(\S+): W/\(q\^2 wp\^2/2v\^2\) = \S+ formula \S+ ratio (\S+);', rd('a9_total_loss').replace(',', ''))]
ok('Theorem G: ratio tends to 1', len(W) == 12 and all(abs(1-r) < 1.4*w for v, w, r in W) and all(abs(1-r) < 1e-3 for v, w, r in W if w == .02), ' '.join('%.4f' % r for v, w, r in W[:6]))
t = rd('a7_finite_path'); E = [[F(x) for x in re.findall(r'E-LW=([-+\d.e]+)', l)] for l in t.splitlines() if l.startswith('v=')]
ok('Theorem E: the difference stays bounded', len(E) == 4 and all(abs(l[-1]-l[-2]) < .25*abs(l[-1]) for l in E))
M = [tuple(map(F, x)) for x in re.findall(r'w=(\S+) v=(\S+): mean over directions (\S+) \+- \S+; \S+ n w\^3 S3/v\^2 = \S+; bound without 2/3 (\S+);', rd('a8_directions'))]
ok('Theorem F: mean over directions below the bound', len(M) == 4 and all(.4*b < a < b for _, _, a, b in M))
C = [tuple(map(F, x)) for x in re.findall(r'L=4,6,8: \S+ \S+ (\S+) \| work on dipoles (\S+) \| zone integral (\S+)', rd('b1_real_space'))]
ok('formula (2.6) against the force in real space', len(C) == 3 and all(abs(a-c) < 2e-3*c and abs(a-b) < 1e-4 for a, b, c in C), ' '.join('%.5f/%.5f' % (a, c) for a, b, c in C))
T = re.findall(r'n=(\S+) v=(\S+) FT=(\S+) w=(\S+): \(D-FT\)/w\^2 = (\S+) (\S+) (\S+) .*?bound up/lo (\S+) (\S+) (\S+)', rd('b3_ewald_table')); n_in = 0; good = True
for n, v, ft, w, d1, d2, d3, b1, b2, b3 in T:
    n, v, ft, w = map(F, (n, v, ft, w))
    for d, b in ((d1, b1), (d2, b2), (d3, b3)):
        if b == '-': continue
        up, lo = map(F, b.split('/')); x = F(d)*w*w+ft-ft*(((n*n+2)/3)**2 if control else 1); n_in += 1; good &= -lo-2e-6 <= x <= up+2e-6
ok('Frank-Tamm: separate program inside the bounds of Theorem D', n_in == 72 and good, '%d values' % n_in)
ok('dark below the threshold, separate program', all(abs(F(x)) < 1e-6 for x in re.findall(r'w=\S+: (\S+?);', rd('b7_ewald_dark').splitlines()[-2])))
T1 = {('0.4', 400): '6.7e-05 2.2e-04 1.9e-03 6.7e-03 2.5e-02 4.6e-02', ('0.4', 700): '2.2e-05 7.0e-05 6.2e-04 2.2e-03 8.2e-03 1.5e-02', ('0.2', 400): '1.0e-04 3.1e-04 2.4e-03 8.0e-03 2.9e-02 5.1e-02',
      ('0.2', 700): '3.3e-05 1.0e-04 7.9e-04 2.6e-03 9.3e-03 1.6e-02', ('0.05', 400): '5.0e-04 1.4e-03 8.7e-03 2.5e-02 7.5e-02 1.2e-01', ('0.05', 700): '1.6e-04 4.5e-04 2.8e-03 7.9e-03 2.4e-02 3.9e-02'}
ok('Table 1', {(r, int(l)): x for r, l, x in re.findall(r'Table 1: r0=(\S+) (\d+) nm: (.*)', rd('a10_numbers'))} == T1)
t = rd('b2_contour_t7'); ok('no darkness for n = 4.3', 'D=[' in t and F(re.search(r'1/alpha=4.9: D=\[\s*(\S+?)[\s\]]', t).group(1)) > 100)
print('RESULT check '+('PASSED' if not bad else 'FAILED (%d)' % bad)); sys.exit(1 if bad else 0)
