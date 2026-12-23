"""Compares the table and the quoted numbers of the paper with fields.json, cells.json and the reference logs.  usage: check_paper.py LOGFOLDER"""
import os, re, sys, json
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); log = lambda n: open(os.path.join(sys.argv[1], n + '.log')).read(); tex = open(os.path.join(here, '..', 'blue-phases.tex')).read(); ok = True
def want(name, cond):
    global ok; print(('ok     ' if cond else 'WRONG  ') + name); ok &= bool(cond)
C = json.load(open(os.path.join(here, 'cells.json'))); FF = json.load(open(os.path.join(here, 'fields.json')))
t = tex[tex.index('\\label{tab:region}'):]; t = t[t.index('\\midrule'):t.index('\\bottomrule')]; rows = re.findall(r'\$([\d.]+)\$: & \$(.*?)\$ \\\\', t); fl = re.findall(r'\]\$ & ([\d, ]+) &', t); lst = lambda s: [F(x) for x in re.findall(r'-?[\d.]+', s)]
want('table: %d strips' % len(C['strips']), len(rows) == 2 * len(C['strips']) and len(fl) == len(C['strips']))
for i, S in enumerate(C['strips']):
    want('strip %s-%s' % tuple(S['kappa']), F(rows[2 * i][0]) == F(S['kappa'][0]) and F(rows[2 * i + 1][0]) == F(S['kappa'][1]) and lst(rows[2 * i][1]) == [F(x) for x in S['left']] and lst(rows[2 * i + 1][1]) == [F(x) for x in S['right']] and [int(x) for x in fl[i].split(',')] == S['fields'])
n = sum(len(S['fields']) for S in C['strips']); want('%d quadrilaterals, %d checks, %d fields' % (n, 4 * n, len(FF)), all(x in tex for x in ('$%d$ quadrilaterals and $%d$ checks' % (n, 4 * n), 'all $%d$ fields' % len(FF))) and '%d vertex tests' % (4 * n) in log('a-region') and '%d vertices proved' % (4 * n) in log('b-region'))
want('interval at kappa = 1', all(any(k == '1' and F(T[-1]) <= F('-1.4') and F(T[0]) >= F('1.929') for k, T in ((S['kappa'][1], S['right'][:1] + ['-1.4']), (S['kappa'][0], S['left']))) for S in C['strips'] if S['kappa'][0] == '1'))
want('gap 1.5e-5', float(re.search(r'at least ([\d.e-]+)', log('a-region')).group(1)) >= 1.5e-5)
m = [F(x) for x in re.search(r'^field 0 .*moments (.*)$', log('a-fields'), re.M).group(1).split()]; E = lambda k, t: float((t * m[0] + k * k * (m[1] + 2 * m[2])) / 4 - m[4 - 1] * F(24494897427, 10 ** 10) + m[4])
want('field 0: r = 0.826, 218 vectors', FF[0]['r'] == [826, 1000] and len(FF[0]['modes']) == 218); want('field 0 at kappa = 1 on the line: %.5f' % E(1, F('1.769800')), abs(E(1, F('1.7698')) + .0076) < 5e-5); want('field 0 at kappa = 0.3 on the line: %.2g; zero at t = 1.06826' % E(F('0.3'), F('1.067668')), abs(E(F('0.3'), F('1.067668')) + 3.4e-5) < 5e-6 and abs(E(F('0.3'), F('1.06826'))) < 1e-6)
want('field 0 at kappa = 0.4, t = 1.08: %.5f' % E(F('0.4'), F('1.08')), abs(E(F('0.4'), F('1.08')) + .0030) < 6e-5); m = [F(x) for x in re.search(r'^field 7 .*moments (.*)$', log('a-fields'), re.M).group(1).split()]; want('field 7 at kappa = 1, t = 1.84: %.5f' % E(1, F('1.84')), abs(E(1, F('1.84')) + .0047) < 5e-5)
want('largest value on the line -1.2e-5', all('-1.22e-05' in log(q + '-line') for q in 'ab')); want('constants of Theorem 3', all('49632.4' in log(q + '-constants') and '0.873633' in log(q + '-constants') and '4218.03' in log(q + '-constants') for q in 'ab'))
a, b = ([l for l in log(q + '-fields').split('\n') if l.startswith('field')] for q in 'ab'); want('moments of both programs equal (%d fields)' % len(a), a == b and len(a) == len(FF)); want('seven controls refused by each program', all(len(re.findall('^control, .*: REFUSED', log(q + '-controls'), re.M)) == 7 and 'ACCEPTED' not in log(q + '-controls') for q in 'ab'))
want('all logs end with OK', all(log(q + '-' + p).rstrip().endswith('OK') for q in 'ab' for p in ('stars', 'line', 'constants', 'controls', 'fields', 'region')))
fd = {float(l.split()[1]): [float(x) for x in re.findall(r'-?\d\.\d{6}', l)] for l in log('figure_data').split('\n') if l.startswith('t ')}; want('planar state at t = 1.84: %.6f' % fd[1.84][2], abs(fd[1.84][2] + .0019) < 6e-5)
print('RESULT check_paper ' + ('OK' if ok else 'FAIL')); sys.exit(0 if ok else 1)
