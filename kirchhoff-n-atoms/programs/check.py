"""Compares the outputs of the programs with the numbers in Section 9 of the paper: check.py DIRECTORY
check.py DIRECTORY control   changes one number in the third digit; the comparison must then fail (exit code 1)."""
import re, sys, os
D = sys.argv[1]; control = 'control' in sys.argv; bad = 0; num = r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?'
def text(n): return open(os.path.join(D, n+'.log')).read()
def test(name, ok):
    global bad; print(('ok     ' if ok else 'FAILED ')+name); bad += not ok
def floats(s): return [float(x) for x in re.findall(num, s)]
near = lambda a, b, tol: abs(a-b) <= tol*abs(b)
L = {n: text(n) for n in ('a1_spectrum','a2_packets','b1_finite_atoms','b2_channels','b3_matched_hole','b4_covariance','b5_closed_cavity')}
for n, t in L.items(): test(n+' came to its end', 'RESULT done' in t and 'nan' not in t)
t = L['a1_spectrum']; row = {(l.split()[0], l.split()[1], l.split('|')[1].strip()): floats(l.split('|')[2])+floats(l.split('|')[3]) for l in t.split('\n') if re.match(r'\d\.\d [01] \|', l)}
r = row[('2.6','1','5')]
if control: r[0] *= 1.002
test('A1: chi 1.707, chi_h 1.024', 'chi (matter) 1.707  chi_h (hole) 1.024' in t)
test('A1: emitted 7.512e-7, predicted 7.514e-7, both starts', near(r[0], 7.512e-7, 1e-4) and near(r[1], r[0], 1e-6) and near(r[2], 7.514e-7, 1e-4))
test('A1: Kirchhoff in every channel, deviation at most 2.1e-4', float(re.search(r'start dependence: ('+num+')', t).group(1)) <= 2.1e-4)
u = [floats(l) for l in t.split('\n') if l.startswith('nu ')]; test('A1: two temperatures', near(u[0][1], .2336, 1e-3) and near(u[0][2], .2334, 1e-3) and near(u[1][1], .01855, 1e-3) and near(u[1][2], .01848, 1e-3))
c = [floats(l) for l in t.split('closed cavity')[1].split('photon number')[0].split('\n')[1:6]]
test('A1: test atom, five ratios', all(near(x[1], y, 2e-4) and near(x[1], x[2], 1.1e-4) for x, y in zip(c, (7.849e-2, 6.725e-3, 5.545e-4, 4.835e-5, 3.785e-6))))
p = floats(t.split('simulated')[1].split('\n')[0]); test('A1: photon numbers 0.143, 0.063 against 0.0068, 0.0002', near(p[0], .143, 3e-3) and near(p[1], .063, 8e-3) and p[4:6] == [.0068, .0002])
w = [floats(l) for l in t.split('bound chi_k')[1].split('peak')[0].split('\n')[1:6]]; test('A1: weak coupling, 21 and 311 times, inside the bound', round(w[0][1])+1 == 21 and round(w[0][2]+1) in (311, 312) and all(x[1] <= x[3] and x[2] <= x[4] for x in w) and near(w[4][1], w[3][1]/10, 1e-2))
test('A2: matrix of three packets, error at most 1.5e-3', float(re.search(r'diagonal size: ('+num+')', L['a2_packets']).group(1)) <= 1.5e-3)
yes, no = L['b2_channels'].split('--- no time reversal'); g = lambda s: [floats(l.split('-1:')[1]) for l in s.split('\n') if l.startswith('beta')]
test('B2: time reversal, each channel at most 1.8e-7', len(g(yes)) == 6 and all(abs(x) <= 1.8e-7 for z in g(yes) for x in z[:2]))
test('B2: no time reversal, sum over channels at most 1e-7', len(g(no)) == 6 and all(abs(z[2]) <= 1e-7 for z in g(no)))
test('B2: no time reversal, single channels violate the law (+59, -24, +28, -11, +11, -6 per cent)', all(near(x, y, .04) for x, y in zip([v for z in g(no)[:3] for v in z[:2]], (.59, -.24, .28, -.11, .11, -.061))))
t = L['b3_matched_hole']; h = [floats(l) for l in t.split('\n') if l.startswith('beta 1')]
test('B3: matched hole at 0.4685: 1.507 and 1.623 photons, 10.8 and 3.3 per cent back', 'nu0 0.46851' in t and near(h[0][2], 1.507, 1e-3) and near(h[1][2], 1.623, 1e-3) and near(h[0][6], .108, 1e-2) and near(h[1][6], .033, 1e-2) and near(h[0][4], 1.673, 1e-3))
q = [float(re.search(r'up/down ('+num+')', l).group(1)) for l in t.split('\n') if l.startswith('test atom') and 'w_d 2.4' in l]; test('B3: two kinds of test atom, 7.508e-4 and 7.469e-4', near(q[0], 7.508e-4, 2e-4) and near(q[1], 7.469e-4, 2e-4))
f = floats(L['b4_covariance'].split('over trace')[1]); test('B4: covariance inequalities on 300 forms', f[0] > 0)
s = [floats(l.split('sqrt(N)*dist')[1].split('|')[0])[3] for l in L['b5_closed_cavity'].split('\n') if 'sqrt(N)*dist' in l]; test('B5: three-level atoms 0.55, 0.46, 0.43, 0.41', all(near(x, y, 1.3e-2) for x, y in zip(s, (.55, .46, .43, .41))) and len(s) == 4)
m = re.findall(r'\|C\(tr\)\|/C\(0\)=(\S+)', L['b5_closed_cavity']); test('B5: the memory returns if atoms and light share one box, and not for continuous momenta', m == ['0.0000', '1.0000'])
tab = {4: (.057, .128, .63, .93), 8: (.028, .061, .38, .64), 16: (.014, .030, .23, .43), 32: (.0072, .015, .13, .27)}; k = 0
for l in L['b1_finite_atoms'].split('\n'):
    if l.startswith('N '):
        N = int(l.split()[1]); v = floats(l.split('4,7:')[1].split('|')[0]); k += 1; test('B1: table of the paper, N = %d' % N, all(near(x, y, 3e-2) for x, y in zip(v, tab[N])))
test('B1: at least two rows', k >= 2)
sys.exit(1 if bad else 0)
