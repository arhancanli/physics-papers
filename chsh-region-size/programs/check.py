"""Compares the outputs of the programs: check.py DIRECTORY   (files modes_a.log, modes_b.log, chain.log)
A and B must agree with each other and with the table of the paper; v must be positive; without the vacuum part v must be negative; the chain must show the values quoted in Section 7.
check.py DIRECTORY control   changes one number of program B in the fourth digit; the comparison must then fail (exit code 1)."""
import re, sys
D = sys.argv[1]; control = 'control' in sys.argv; bad = 0
def rows(name, start): return [dict(re.findall(r'([A-Za-z_()0-9/]+)=(\S+)', l)) for l in open(f'{D}/{name}') if l.startswith(start)]
def test(name, ok):
    global bad; print(('ok     ' if ok else 'FAILED ')+name); bad += not ok
near = lambda a, b, tol: abs(float(a)-float(b)) <= tol*abs(float(b))
A, B, C = rows('modes_a.log', 'A x='), rows('modes_b.log', 'B x='), rows('chain.log', '  block=')
if control: B[1]['kappa'] = str(float(B[1]['kappa'])*1.0005)
paper = [('0.1', .0884, .00435, 2.27e-14, .0516, 2.3e-15), ('0.5', .0152, .00473, 9.63e-31, .00455, 8.7e-33), ('1.0', .000982, .000252, 1.73e-63, .000393, 1.3e-66)]
test('three rows from each program', len(A) == len(B) == 3)
for a, b, p in zip(A, B, paper):
    test('A = B at m r = '+p[0], a['x'] == b['x'] == p[0] and all(near(a[k], b[k], 2e-5) for k in ('kappa', 'eta', 'P(a1)', 'P11/P', 'loss', 'P22/P', 'V/P', 'V')))
    test('table of the paper', all(near(a[k], v, 4e-3) for k, v in zip(('kappa', 'eta', 'P(a1)', 'V/P'), p[1:5])) and 2*float(a['V']) >= p[5] and 2*float(b['V']) >= p[5])
    test('bound of Lemma 3.1 holds, control without vacuum part is negative', a['lemma_bound_holds'] == 'True' and float(a['control_without_vacuum_part_V/P']) < 0)
want = {('8', '1'): None, ('30', '1'): 9.2e-14, ('60', '1'): 1.4e-13, ('60', '2'): None, ('90', '2'): 3.0e-32}; seen = {(c['block'], c['sites']): float(c['V']) for c in C}
for k, v in want.items(): test(f'chain, block {k[0]}, {k[1]} missing', k in seen and (seen[k] < 0 if v is None else near(seen[k], v, 4e-2)))
sys.exit(1 if bad else 0)
