# Reads the logs of all programs, checks every test and every control, and checks that the numbers in the paper are the numbers in the logs.
# usage: python3 check_paper.py LOGDIR      exit status 0 only if everything agrees
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'logs')
tex = open(os.path.join(here, '..', 'lower-critical-field.tex'), encoding='utf-8').read(); bad = []; n = 0
def log(name):
    p = os.path.join(logs, name+'.log')
    if not os.path.exists(p): bad.append('missing log '+name); return ''
    s = open(p, encoding='utf-8').read()
    if name[:7] != 'control' and ('RESULT' not in s or re.search(r'Traceback|STOP|MEMORY', s)): bad.append('incomplete log '+name)
    return re.sub(r'np\.float64\(([^)]*)\)', r'\1', s)
def ok(cond, what):
    global n; n += 1
    if not cond: bad.append(what)
def num(pat, s, what, k=1):
    m = re.search(pat, s)
    if not m: bad.append('not found: '+what); return float('nan')
    return float(m.group(k))
def nums(pat, s): return [float(x) for x in re.findall(pat, s)]
def intex(row, what): ok(row in tex, 'the paper does not contain %s: %s' % (what, row))
# --- constants
for name in ('constants_ball', 'constants_walk'):
    s = log(name)
    for c, lo, hi in (('I_2', .64288, .64289), ('I_3', .45534 if name == 'constants_ball' else .4553, .45535), ('W_3', 0, .252732 if name == 'constants_ball' else .27)):
        m = re.search(c+r' in \[([\d.]+), ([\d.]+)\]', s); ok(m and lo < float(m.group(1)) <= float(m.group(2)) < hi, name+' '+c)
for name in ('control_ball', 'control_walk'): ok('REFUSED' in log(name), name+' was not refused')
# --- Table 1
tb, tf = log('table_ball'), log('table_float'); fl = {}
for m in re.finditer(r'ROW d (\d) U/J (\S+) g2J (\S+) \[(.*?)\] limit (\S+)', tf): fl[int(m[1]), float(m[2]), float(m[3])] = [float(x) for x in m[4].split(',')]+[float(m[5])]
rows = re.findall(r'ROW d (\d) U/J (\S+) g2J (\S+) .*? >= \[(.*?)\] limit >= (\S+)', tb); ok(len(rows) == 6, 'table_ball rows')
GT = {'0.0001': '$10^{-4}$', '1': '$1$'}
def table1(): return ['$%s$&$%s$&%s&' % (d, u, GT[g])+'&'.join('$%.5f$' % float(x) for x in v.split(',')+[l])+r'\\' for d, u, g, v, l in rows]
for r, (d, u, g, v, l) in zip(table1(), rows):
    intex(r, 'row of Table 1'); a = [float(x) for x in v.split(',')+[l]]; b = fl.get((int(d), float(u), float(g)), [9]*5)
    ok(all(-3e-5 < y-x < 5e-5 for x, y in zip(a, b)), 'the two programs differ in the row %s %s %s: %s %s' % (d, u, g, a, b))
def large():
    m = re.search(r'LARGE .*? >= \[(.*?)\]', tb); return '$, $'.join('%.4f' % float(x) for x in m[1].split(','))
intex('$'+large()+'$', 'large g^2J')
# --- Tables 2, 3
sz = log('sizes')
def table2(): return ['$%s$&$%s$&$%s$&$%s$&$%s$' % m+r'\\' for m in re.findall(r'THERMAL U/J (\S+) T/J (\S+) nu (\S+) nu2 \S+ a_T/J (\S+) zero temperature (\S+)', sz)]
def sci(x, k=1): a, b = ('%.*e' % (k, float(x))).split('e'); return r'$%s\cdot10^{%d}$' % (a, int(b))
NAMES = (r'$1\,\mu$m, $1\,$K, $1$', r'$10\,\mu$m, $24\,$K, $0.01$', r'$20\,$nm, $10\,$K, $1$')
ARR = re.findall(r'ARRAY .*?1/g\^2 = (\S+) K, g\^2J = (\S+), length/a = (\S+), H_0 = (\S+) T, London = (\S+) T, ratio (\S+)', sz)
def table3(): return ['%s&%s&$%s$&%s\\,T&%s\\,T&$%s$' % (nm, sci(m[1]), m[2], sci(m[3], 2), sci(m[4], 2), m[5])+r'\\' for nm, m in zip(NAMES, ARR)]
def invg(): return '%d' % round(float(ARR[0][0]), -1)
for r in table2(): intex(r, 'row of Table 2')
for r in table3(): intex(r, 'row of Table 3')
ok(len(table2()) == 5 and len(table3()) == 3, 'sizes'); intex(r'k_B\cdot'+invg()+r'\,$K', '1/g^2')
# --- first set
q = {}; s = log('one_diagonalisation'); conv = '\n'.join(l for l in s.splitlines() if 'RESULT L ' in l and 'ARTEFACT' not in l)
ok(len(nums(r'violations (\d+)', conv)) == 3 and not any(nums(r'violations (\d+)', conv)), 'one_diagonalisation: violation')
q['one_mult'] = max(nums(r"'mult': \(\(?([\d.]+)", conv)); q['one_all'] = max(nums(r"'(?:mult|rank1|gen)': \(\(?([\d.]+)", conv)); q['one_T'] = num(r'L_T ring4 T>0 max needed/allowed ([\d.]+) +violations 0', s, 'one T>0')
q['one_Tc'] = num(r'cost of T=0 used at T>0 gives ([\d.]+)', s, 'one T control'); q['one_cut'] = num(r'ARTEFACT CONTROL.*violations (\d+)', s, 'cut control')
ok(q['one_all'] < 1 < 1.3*q['one_all'] and q['one_T'] < 1 < q['one_Tc'] and q['one_cut'] > 0, 'first set')
s = log('one_flux'); q['one_flux'] = num(r'flux inequality: min ratio ([\d.]+)', s, 'flux'); c = num(r'control 2pi->1\.3\*2pi: ([\d.]+)', s, 'flux control'); q['one_fluxc'] = c
ok(num(r'holonomy lemma: violations (\d+)', s, 'holonomy') == 0 and q['one_flux'] >= 1 > c, 'one_flux'); ok(min(nums(r'lammin\(D-W\)=(\S+)', s)) > -1e-6, 'one_flux duality')
# --- second set
s = log('two_diagonalisation'); r2 = nums(r'max needed/allowed ([\d.]+)', s); ok(min(nums(r'min margin (\S+)', s)) > -1e-9 and len(r2) >= 13, 'two_diagonalisation'); t = log('two_large')
r2 += nums(r'needed/allowed\(uniform W\) ([\d.]+)', t); q['two_mult'] = max(r2); ok(q['two_mult'] < 1 and min(nums(r'max RHS \S+ margin (\S+)', t)) > 0, 'two_large')
q['two_best'] = max(nums(r'best RHS/dE ([\d.]+)', s)); ok(q['two_best'] <= 1, 'two best')
ok(num(r'control cost/5: margin (\S+)', s, 'cost/5 control') < 0 and num(r'W=l_1 without the cost: margin (\S+)', s, 'no cost control') < 0, 'a control of two_diagonalisation did not fail')
q['two_op'] = min(nums(r'best S ([\d.]+)', s)); ok(q['two_op'] >= 0 and min(nums(r'min E\(A,h\)-E\(0,0\) (\S+)', s)) >= 0, 'operator inequality or Gaussian domination')
a = nums(r"'as stated': ([-\d.]+)", t); b = nums(r"'J/2 x1\.1': ([-\d.]+)", t); e = nums(r"'cost x0\.5': ([-\d.]+)", t); f = nums(r"'cost x0\.6': ([-\d.]+)", t)
ok(len(a) == 3 and min(a) >= 0 and min(b) < 0 and max(e) < 0 and min(f) < 0, 'controls of two_large')
s = log('two_sectors'); ok(min(nums(r'min margin of \(2\.3\) ([-\d.]+)', s)) > -1e-7 and sum(nums(r'outside N=0: (\d+)', s)) == 0, 'two_sectors')
s = log('two_flux'); q['two_flux'] = min(float(x) for x in re.findall(r"^\(\d+, \d+\) \(([\d.]+)", s, re.M)); ok(num(r'violations (\d+)', s, 'viol') == 0 and q['two_flux'] >= 1, 'two_flux')
q['two_runs'] = num(r'runs (\d+)', s, 'runs'); ok(num(r'plaquettes (\S+)', s, 'hol') > -1e-6 and num(r'random quadrilaterals: min (\S+)', s, 'quad') > -1e-9 and num(r'must be negative\): (\S+)', s, 'sign control') < -1, 'two_flux holonomy')
# --- third set
s = log('three_thermal'); m2 = log('three_thermal_more'); q['three_T'] = max(num(r'generic logdet \(([\d.]+)', x, 'logdet') for x in (s, m2)); ok('thermal violation: False' in s and 'thermal2 ok: True' in m2, 'three_thermal')
q['three_end'] = num(r'needed/exact cost mult \(([\d.]+)', s, 'end'); q['three_cost'] = num(r'cost/paper bound \(([\d.]+)', m2, 'cost'); q['three_alt'] = num(r'cost/alternative bound \(([\d.]+)', m2, 'alt'); ok(max(q['three_cost'], q['three_alt']) <= 1+1e-9, 'cost bounds')
s = log('three_control'); m = re.search(r'without entropy ([\d.]+), with entropy ([\d.]+)', s[s.find('RESULT'):]); q['three_c'], q['three_cw'] = float(m[1]), float(m[2]); ok(q['three_c'] > 1 > q['three_cw'], 'three_control')
s = log('three_information'); q['three_info'] = num(r'info/logdet max ([\d.]+)', s, 'info'); ok('info violation: False' in s, 'three_information')
s = log('three_insulator_small'); ok('insulator violation: False' in s and 'insulator violation: False' in log('three_insulator_t4'), 'three_insulator'); q['three_coef'] = num(r'open 2x2 r 20\.0(?:.|\n)*?J\^4/U\^3\) ([\d.]+)', s, 'coefficient')
ok(num(r'smallest \(b_min - bound\) (\S+)', log('three_density'), 'density') >= 0, 'three_density')
F = {'one_mult': '%.2f', 'one_all': '%.2f', 'one_T': '%.2f', 'one_Tc': '%.2f', 'one_flux': '%.2f', 'one_fluxc': '%.2f', 'two_mult': '%.2f', 'two_flux': '%.2f', 'three_T': '%.2f', 'three_end': '%.2f', 'three_c': '%.3f', 'three_cw': '%.2f', 'three_info': '%.2f', 'three_coef': '%.3f', 'two_runs': '%d'}
def section(): i = tex.find(r'\label{sec:tests}'); return tex[i:]
for k, f in F.items(): ok('$'+f % q[k]+'$' in section(), 'the section on tests does not contain %s = %s' % (k, f % q[k]))
if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[2] == 'show': print(q); print('\n'.join(table1()+table2()+table3())); print(large(), invg())
    print('%d checks, %d failed' % (n, len(bad)))
    for b in bad: print('  FAILED:', b)
    print('RESULT', 'all results agree with the paper' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
