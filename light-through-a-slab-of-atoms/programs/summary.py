# Reads the logs and compares them with the numbers in the paper. usage: summary.py LOGDIR [control]
# With the word control, one number is changed after reading (C1 = 3.4... becomes 3.9...). Then the comparison must fail, and the exit code is 0 only if it does.
import os, re, sys
D = sys.argv[1]; control = len(sys.argv) > 2 and sys.argv[2] == 'control'; bad = []
def rd(n):
    try: return open(os.path.join(D, n+'.log')).read()
    except OSError: bad.append(n+': missing'); return ''
def need(n, c, what):
    if not c: bad.append(n+': '+what)
logs = ['a_slab', 'a_static', 'a_bounds', 'a_index', 'a_example', 'a_constants', 'a_lattice', 'a_time', 'a_time_front', 'b_const', 'b_lemma', 'b_slab', 'b_example', 'c_layers', 'c_pulse', 'c_numbers', 'c_bounds', 'd_constants', 'e_packet', 'figures', 'controls']
t = {n: rd(n) for n in logs}
if control:
    s = t['a_constants'].replace('C1 = 3.4', 'C1 = 3.9')
    if s == t['a_constants']: sys.exit('CONTROL BROKEN: nothing was changed')
    t['a_constants'] = s
for n in logs: l = t[n].strip().split('\n'); need(n, l[-1].startswith('RESULT ok'), 'no RESULT ok'); need(n, 'BAD' not in t[n] and 'Error' not in t[n], 'error in the log')
def num(n, p):
    m = re.search(p, t[n]); need(n, m, 'number not found: '+p); return [float(x) for x in m.groups()] if m else [float('nan')]*9
for n, p in (('a_constants', r'C1 = ([\d.]+)  C2 = ([\d.]+)  C3 = ([\d.]+)'), ('d_constants', r'C1 <= ([\d.]+)  C2 <= ([\d.]+)  C3 <= ([\d.]+)')):
    c = num(n, p); need(n, c[0] <= 3.43 and c[1] <= 1.76 and c[2] <= 3.91, 'constants of Lemma 4.3')
need('a_constants', num('a_constants', r'= ([\d.]+) \(< 4.9\)')[0] < 4.9, 'static norm'); need('d_constants', num('d_constants', r'static norm <= ([\d.]+)')[0] < 4.9, 'static norm')
v = num('b_const', r'V1 ([\d.]+) V2 ([\d.e-]+) V3 ([\d.e-]+)'); need('b_const', v[0] <= .16521 and v[1] <= 2.8e-4 and v[2] <= 5.2e-7, 'V_d')
for p, m in ((r'V <= ([\d.]+)', .1655), (r'V\* <= ([\d.]+)', .1661), (r'V\*\* <= ([\d.]+)', .4143), (r'sum d\^2V <= ([\d.]+)', .1664), (r'G/\(e\^G-1\) <= ([\d.]+)', 1.81)): need('b_const', num('b_const', p)[0] <= m, p)
for n in ('a_bounds', 'a_index', 'b_slab', 'c_bounds'): need(n, 'violations 0' in t[n], 'violations')
d = [num('a_example', r'r0 = 0.05 a, floating point.*?delay \(n_g-1\) l/c = ([\d.]+)')[0], num('b_example', r'r0 0.05 .*?delay ([\d.]+) ps')[0], num('c_numbers', r'delay ([\d.]+) ps')[0]]
need('example', all(abs(x-1.834) < 6e-4 for x in d), 'delay '+str(d)); need('a_time', 'front: max |E_tr| for t-z<0: 0.000e+00' in t['a_time'], 'front')
m = num('c_pulse', r'\) ([\d.]+) ; \(n_g-1\) l = ([\d.]+)'); need('c_pulse', abs(m[0]-m[1]) < 1.5, 'delay'); need('controls', t['controls'].count('REJECTED') == 4 and 'PASSED' not in t['controls'], 'a false statement passed')
e = num('e_packet', r'M   4: .*growth rate ([\d.]+)')+num('e_packet', r'0.1: ([\d.]+) \(paper: 0.04'); need('e_packet', e[0] > 0 and e[1] <= 0.04, 'oblique packet')
if control:
    bad = [b for b in bad if b == 'a_constants: constants of Lemma 4.3']   # the changed number itself must be found
    print('CONTROL OK: the changed log was rejected (%s)' % bad[0] if bad else 'CONTROL FAILED: a false log was accepted'); sys.exit(not bad)
for b in bad: print('PROBLEM', b)
print('delay of the example, three sets of programs: %.4f, %.4f, %.4f ps' % tuple(d)); print('ALL PARTS OK' if not bad else 'NOT OK'); sys.exit(bool(bad))
