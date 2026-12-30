# Compares stored or new outputs with the numbers in the paper.   usage: check.py LOGDIR [FACTOR]
# FACTOR (default 1) multiplies the depth of the trap that is expected; verify.sh calls this program once with the paraxial value (factor 1.0898), and that call must fail.
import os, re, sys
D = sys.argv[1]; FA = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; bad = 0
rd = lambda n: open(os.path.join(D, n+'.log')).read()
def lim(name, ok):
    global bad; bad += not ok; print('%-76s %s' % (name, 'ok' if ok else 'FAILED'))
def le(name, got, paper, slack=.06):       # an upper bound printed in the paper: not below the computed number, and not much above it
    lim('%-44s %-11.6g paper <= %-9.4g' % (name, got, paper), got <= paper <= got*(1+slack))
def ck(name, got, want, tol): lim('%-44s %-11.6g paper %-10.6g' % (name, got, want), abs(got-want) <= tol)
for n in ('bound', 'beam', 'table', 'beamtest', 'atomtest', 'toy', 'algebra', 'remainder', 'second', 'figure'): lim(n+' complete', 'RESULT %s done' % n in rd(n) and not re.search(r'\bnan\b|Warning|Traceback|CONTROL FAILED', rd(n)))
s = rd('beam'); v = {k: float(x) for k, x in re.findall(r'^  (\w+)\s+([-\d.e+]+)(?: \.\. [-\d.e+]+)?$', s, re.M)}; hi = {k: float(x) for k, x in re.findall(r'^  (\w+)\s+[-\d.e+]+ \.\. ([-\d.e+]+)$', s, re.M)}
ck('depth (uK)', v['depth_uK'], 598.8*FA, .05); ck('alpha', v['al'], 4.54939, 5e-6); ck('b (um)', v['b_um'], 2.9526, 5e-5); ck('F', v['F'], 4.2013e-5, 5e-10); ck('s', v['s'], 17.436, 5e-4); ck('field (V/m)', v['E0_SI'], 2.098e7, 5e3)
for k, w in (('tx', 1.565), ('ty', 1.476), ('tz', 6.271), ('period_us', 1.435), ('period_z_us', 5.918)): ck('period '+k, v[k], w, 6e-4)
for k, w in (('sigma_x_um', .0848), ('sigma_z_um', .1723)): ck(k, v[k], w, 6e-5)
le('P(outside), all digits', hi['pout'], .0095); le('field outside, five digits', v['g2']**.5, .29209); ck('photons per s', v['scat'], .0145, 5e-5); ck('recoil+zero point e_0', v['E0_uK'], 37.5, .05)
le('y(0)', hi['y0_uK'], 40.3); le('y_*', hi['yt_uK'], 41.1); le('sqrt(D/2M)', hi['DM_uK'], 34.0); le('p', hi['pc2']**.5, .0972); le('C_0', hi['c0'], 1.229e-4); le('2 C_0', 2*hi['c0'], 2.5e-4); le('rate per s', hi['rate_per_s'], 7.93e-5); le('rate per s, theorem', hi['rate_per_s'], 8.0e-5); le('Delta(1 s)', hi['Delta_T'], 3.25e-4); le('delta/depth', hi['dV_rel'], 6.52e-4); le('delta/depth, theorem', hi['dV_rel'], 6.6e-4)
VB = re.search(r'V_2..V_8: (.*)', s)[1].split(); lim('seven bounds of V_n are there', len(VB) == 7)
for x, w in zip(VB, (2.01e-9, 4.37e-14, 1.20e-12, 4.63e-16, 8.83e-18, 7.80e-20, 4.26e-22)): le('bound of V_n', float(x), w)
RG = re.findall(r'region sigma<=([\d.]+): half_length_um=([\d.]+) sup_ratio=([\d.]+) outside<=([\d.]+)', s); lim('five regions are there', [float(x[0]) for x in RG] == [4, 3, 2, 1.5, 1])
for (sg, L, r, p), (LL, q, w) in zip(RG, ((11.9, .2922, .0095), (8.9, .3434, .0103), (6., .4891, .0138), (4.5, .6102, .0202), (3., .7842, .0533))): le('half length', float(L), LL); le('  field outside', float(r), q); le('  P(outside)', float(p), w)
m = re.search(r'excited<=([\d.e-]+)   bare start: extra norm=([\d.e-]+) error<=([\d.e-]+) excited<=([\d.e-]+) outside<=([\d.]+)', s)
for n, x, w in zip(('excited', 'F/omega', 'bare: error', 'bare: excited', 'bare: outside'), m.groups(), (1.1e-7, 9.81e-4, 1.4e-3, 1.8e-6, .010)): le(n, float(x), w, .08)
m = re.search(r'delta/depth<=([\d.e-]+), 0.01 hbar/delta=([\d.]+)', s); le('delta without spin', float(m[1]), 7.5e-5); ck('time without delta', float(m[2]), 1.7, .05)
m = re.search(r'radius ([\d.]+) um after ([\d.]+) us; width after 1 s ([\d.]+)', s); ck('radius', float(m[1]), 1.287, 6e-4); ck('free packet, half outside', float(m[2]), 2.9, .05); ck('free packet, width', float(m[3]), .37, .005)
O = {int(n): float(t) for n, t in re.findall(r'order=(\d) N1=\d rate_per_s=\S+ time=([\d.e+-]+)', rd('bound'))}
for n, w in ((2, .24e-9), (3, 24e-9), (4, 7.7e-6), (5, .47e-3), (6, 25e-3), (7, 4.3), (8, 133)): lim('time of order %d: %.4g, paper %.3g (not above)' % (n, O[n], w), w <= O[n] <= w*1.04)
lim('control: order 9 refused', 'order 9 is refused' in rd('bound')); ck('time with the weights of the theorem', .01/hi['rate_per_s'], 126, .5)
T = {r[0]: r[1:] for r in re.findall(r'P=([\d.]+) depth_mK=([\d.]+) period_us=([\d.]+) rate_per_s=([\d.e+-]+) delta=([\d.e+-]+) photons_per_s=([\d.e+-]+) outside\([\d.]+\)<=([\d.]+)', rd('table'))}
for P, w in {'0.1': (.060, 4.54, 4.7e-6, 6.4e-4, .0015, .098), '0.3': (.180, 2.62, 1.6e-5, 6.4e-4, .0044, .032), '1': (.599, 1.44, 8e-5, 6.6e-4, .0145, .0095), '3': (1.80, .83, 4.6e-4, 7e-4, .044, .0033), '10': (5.99, .45, 6.3e-3, 7.7e-4, .15, .0016), '30': (18.0, .26, .15, 9.2e-4, .44, .027)}.items():
    x = list(map(float, T[P])); ck(P+' W depth', x[0], w[0], .006*w[0]); ck(P+' W period', x[1], w[1], .012*w[1]); le(P+' W rate', x[2], w[2], .08); le(P+' W delta', x[3], w[3], .08); ck(P+' W photons', x[4], w[4], .05*w[4]); le(P+' W outside', x[5], w[5], .07)
le('30 W, 0.1 s', float(re.search(r'outside\(0.1\)<=([\d.]+)', rd('table'))[1]), .0013, .09); le('100 W, 1 ms', float(T['100'][5]), .0006, .15)
s = rd('second'); g = lambda k: float(re.search(k+r'\s+([-\d.e+]+)', s)[1])
for n, k, x in (('alpha', 'alpha', v['al']), ('depth', 'depth', v['depth_uK']), ('y(0)', 'y0', v['y0_uK']), ('y_*', 'y_t', v['yt_uK']), ('C_0', r'\nc0', v['c0']), ('rate', 'rate per s', v['rate_per_s']), ('delta', 'd/depth', v['dV_rel'])): lim('programs 1 and 2 agree: %s %.8g %.8g' % (n, x, g(k)), abs(g(k)/x-1) < 2e-6)
le('field outside, program 2', g('sup outside'), v['g2']**.5, .01)
s = rd('beamtest'); lim('periods by finite differences', len(re.findall(r'differences: ([\d.]+) us \(interval program ([\d.]+)\)', s)) == 3 and all(abs(float(a)-float(c)) < 3e-4 for a, c in re.findall(r'differences: ([\d.]+) us \(interval program ([\d.]+)\)', s)) and s.count('finite differences') == 3)
w = [float(x) for x in re.findall(r'e\^-2 along . at ([\d.]+)', s)]; ck('spot along x', w[0], 1.09, .005); ck('spot along y', w[1], 1.03, .005); ck('peak intensity', float(re.search(r'peak intensity ([\d.e+]+)', s)[1]), 5.84e11, 5e8); lim('closed form of the beam', float(re.search(r'200 points: ([\d.e-]+)', s)[1]) < 1e-12)
ck('power through the focal plane / formula', float(re.search(r'formula = ([\d.]+)', s)[1]), 1, 2e-6); lim('X - Q at the points of the quadrature at most x_00', float(re.search(r'largest X - Q: ([-\d.e+]+) uK', s)[1]) <= v['x00_uK']); lim('no point near the focus above the bound of Lemma 6.1', float(re.search(r'near the focus: ([\d.]+)', s)[1]) <= 1+3e-4)
lim('field found outside below the bound', float(re.search(r'found ([\d.]+)', s)[1]) < v['g2']**.5); ck('y(0) by quadrature', float(re.search(r'quadrature ([\d.]+)', s)[1]), 35.1, .06)
s = rd('atomtest'); ck('alpha(0)', float(re.search(r'alpha\(0\) = ([\d.]+)', s)[1]), 4.5, 1e-8); ck('alpha(omega), closed series', float(re.search(r'alpha\(omega\) = ([\d.]+)', s)[1]), 4.54938877, 1e-8); ck('V_4', float(re.search(r'V_4 = (-[\d.]+)', s)[1]), -22.4, .05); m = re.search(r'Lemma 4.1: (\d+) random functions tested; largest ratio .* = ([\d.]+) \(must.*estimate: ([\d.]+)', s); lim('Lemma 4.1 on 2996 random functions', int(m[1]) == 2996 and float(m[2]) <= 1 and float(m[3]) <= 1)
r = [float(x) for x in re.findall(r'^ \d   \S+   \S+   ([\d.]+)', s, re.M)]; lim('norms of T_1..T_7 below the bounds', len(r) == 7 and max(r) < 1 and abs(r[0]-.886) < 2e-3 and abs(r[1]-.072) < 2e-3)
s = rd('algebra'); lim('algebra', float(re.search(r'points ([\d.e-]+)', s)[1]) < 1e-16 and float(re.search(r'a_p: ([\d.e-]+)', s)[1]) > .1 and len(re.findall(r'V_\{n,l\} ([\d.e-]+) .*Res\| ([\d.e-]+) against', s)) == 3 and all(float(a) < 1e-15 and float(c) < 1e-15 for a, c in re.findall(r'V_\{n,l\} ([\d.e-]+) .*Res\| ([\d.e-]+) against', s)))
TY = re.findall(r'\(relative\) ([\d.e-]+) .*t=300: ([\d.e-]+)  \(300 x residual ([\d.e-]+)\)', rd('toy')); lim('toy atom: four cases, V symmetric', len(TY) == 4 and all(float(a[0]) < 1e-14 for a in TY))
lim('toy atom: true error below time x residual', all(float(a) < float(c) for a, c in re.findall(r't=300: ([\d.e-]+)  \(300 x residual ([\d.e-]+)\)', rd('toy'))))
R = re.findall(r'N = (\d): .*50 cycles ([\d.e-]+) .*residual x t ([\d.e-]+); proved bound R_0 t ([\d.e-]+); .* V ([\d.e-]+)', rd('remainder')); lim('remainder: four orders', len(R) == 4)
for (n, a, c, d, e), w in zip(R, ((3.0e-6, 3.4e-3, 3.0e-2), (1.8e-9, 3.1e-6, 2.8e-4), (None, 8.0e-9, 4.4e-6), (None, 6.1e-11, 2.8e-6))): lim('remainder N=%s: %s %s %s' % (n, a, c, d), (abs(float(a)/w[0]-1) < .05 if w[0] else float(a) < 3e-11) and all(abs(float(x)/y-1) < .03 for x, y in zip((c, d), w[1:])) and float(a) < float(c) < float(d) and float(e) > .06)      # N = 6, 8: accuracy of the evolution about 3e-11
ck('alpha in the basis of the remainder test', float(re.search(r'alpha\(omega\) = ([\d.]+)', rd('remainder'))[1]), 4.54938877, 2e-7)
print('CHECK', 'PASSED' if not bad else 'FAILED (%d)' % bad); sys.exit(bad > 0)
