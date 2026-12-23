# check_paper.py: compares the logs with each other and with the numbers printed in the paper. Fails (exit 1) on the first difference.
import re, sys, pathlib
here = pathlib.Path(__file__).resolve().parent
logs = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / 'logs'
tex = (here.parent / 'finite-twist.tex').read_text()
L = {n: (logs / (n + '.log')).read_text() for n in ('constants_1', 'constants_2', 'constant_d2_better', 'section10_second', 'tests_energy', 'tests_constant', 'tests_pointer', 'tests_spin')}
bad = 0
def need(ok, what):
    global bad
    print(('ok    ' if ok else 'WRONG ') + what)
    bad += not ok
for n, t in L.items(): need('RESULT' in t and 'Traceback' not in t, n + ': complete log')
one = [float(x) for x in re.findall(r"m>= ([0-9.]+)", L['constants_1'])]
two = [float(x) for x in re.findall(r"m_d in \[([0-9.]+),", L['constants_2'])] + [float(re.search(r"m_3prime\(e\*\) = \[([0-9.]+)", L['constants_2']).group(1))]
for a, b, lim, name in zip(one, two, (.036, .136, .088), ('m_2', 'm_3', "m_3'")):
    need(a >= lim and b >= lim, f'{name}: {a:.5f} and {b:.5f} are at least {lim}'); need(f'{lim:.3f}' in tex, f'{lim:.3f} is printed in the paper')
better = float(re.search(r"m_2\^\+ >= ([0-9.]+)", L['constant_d2_better']).group(1)); need(better >= .0565 and '0.0565' in tex, f'better constant {better:.5f}')
ten = L['section10_second']; J = [float(x) for x in re.search(r'J_2 in \[([0-9.]+),([0-9.]+)\] J_3 in \[([0-9.]+),([0-9.]+)\]', ten).groups()]; s1 = [float(x) for x in re.search(r'm_\{2,1\} in \[([0-9.]+),.*m_\{3,1\} in \[([0-9.]+),', ten).groups()]
need(all(abs(a - b) < 1e-3 for a, b in zip(J, (.323, .323, .175, .175))) and r'J_2\approx0.323,\ J_3\approx0.175' in tex, 'J_2, J_3 of Theorem 10.1')
need(s1[0] >= .54 and s1[1] >= .75 and 'at least $0.54$ for $d=2$ and at least $0.75$ for $d=3$' in tex, f'spin 1: {s1[0]:.4f} and {s1[1]:.4f}')
again = float(re.search(r'order constant >= ([0-9.]+)', ten).group(1)); need(again >= .0565 and 'RESULT section10_second True' in ten, f'better constant, second program {again:.5f}')
need('with $c_2=0.036$, $c_3=0.136$, $C_2=0.307$, $C_3=0.289$ (hopping $1$)' in tex and '$[0.072,0.613]$ for $d=2$ and in $[0.272,0.578]$ for $d=3$' in tex and 6**.5/8 <= .307 and 12**.5/12 <= .289, 'constants of the abstract')
xy = [float(x) for x in re.findall(r"XY all \(A,h\) ([0-9.]+)", L['tests_constant'])]; fe = [float(x) for x in re.findall(r"isotropic ferromagnet ([0-9.]+)", L['tests_constant'])]
need(len(xy) == 5 and max(xy) <= 1, f'needed constant for the XY model at most {max(xy):.3f}'); need(min(fe) > 1.05, f'control ferromagnet at least {min(fe):.2f}')
pts = [(float(a), float(b)) for a, b in re.findall(r"4x4 phi ([0-9.]+) XY dE ([0-9.]+)", L['tests_energy'])]
need(len(pts) == 8, 'eight twists on the 4 x 4 torus')
for a, b in pts: need(.036 * a * a <= b <= .3062 * a * a + 1e-3 and f'({a:.4f},{b:.4f})' in tex, f'point ({a:.4f},{b:.4f}) of the figure')
print('RESULT check_paper', 'FAILED' if bad else 'passed'); sys.exit(1 if bad else 0)
