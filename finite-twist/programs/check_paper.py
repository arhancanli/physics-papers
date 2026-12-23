# check_paper.py: compares the logs with each other and with the numbers printed in the paper. Fails (exit 1) on the first difference.
import re, sys, pathlib
here = pathlib.Path(__file__).resolve().parent
logs = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / 'logs'
tex = (here.parent / 'finite-twist.tex').read_text()
L = {n: (logs / (n + '.log')).read_text() for n in ('constants_1', 'constants_2', 'constant_d2_better', 'section10_second', 'tests_energy', 'tests_constant', 'tests_pointer', 'tests_spin', 'temperature_1', 'temperature_2', 'temperature_3', 'simpler_form_1', 'simpler_form_2', 'zero_temperature_1', 'zero_temperature_2', 'tests_lemma', 'tests_winding', 'tests_finite', 'every_size_1', 'every_size_2')}
bad = 0
def need(ok, what):
    global bad
    print(('ok    ' if ok else 'WRONG ') + what)
    bad += not ok
for n, t in L.items(): need('RESULT' in t and 'Traceback' not in t, n + ': complete log')
one = [float(x) for x in re.findall(r"m>= ([0-9.]+)", L['constants_1'])]
two = [float(x) for x in re.findall(r"m_d in \[([0-9.]+),", L['constants_2'])] + [float(re.search(r"m_3prime\(e\*\) = \[([0-9.]+)", L['constants_2']).group(1))]
for a, b, lim, name in zip(one, two, (.036, .136, .088), ('m_2', 'm_3 without (4.2)', "m_3'")):
    need(a >= lim and b >= lim, f'{name}: {a:.5f} and {b:.5f} are at least {lim}'); need(lim == .136 or f'{lim:.3f}' in tex, f'{lim:.3f} is printed in the paper')
better = float(re.search(r"m_2\^\+ >= ([0-9.]+)", L['constant_d2_better']).group(1)); need(better >= .0565 and '0.0565' in tex, f'better constant {better:.5f}')
ten = L['section10_second']; J = [float(x) for x in re.search(r'J_2 in \[([0-9.]+),([0-9.]+)\] J_3 in \[([0-9.]+),([0-9.]+)\]', ten).groups()]; s1 = [float(x) for x in re.search(r'm_\{2,1\} in \[([0-9.]+),.*m_\{3,1\} in \[([0-9.]+),', ten).groups()]
need(all(abs(a - b) < 1e-3 for a, b in zip(J, (.323, .323, .175, .175))) and r'J_2\approx0.323,\ J_3\approx0.175' in tex, 'J_2, J_3 of Theorem 12.1')
need(s1[0] >= .54 and s1[1] >= .75 and 'at least $0.54$ for $d=2$ and at least $0.75$ for $d=3$' in tex, f'spin 1: {s1[0]:.4f} and {s1[1]:.4f}')
again = float(re.search(r'order constant >= ([0-9.]+)', ten).group(1)); need(again >= .0565 and 'RESULT section10_second True' in ten, f'better constant, second program {again:.5f}')
need('with $c_2=0.036$, $c_3=0.145$, $C_2=0.307$, $C_3=0.289$.' in tex and 'between $0.072$ and $0.613$ for $d=2$, and between $0.290$ and $0.578$ for $d=3$' in tex and 6**.5/8 <= .307 and 12**.5/12 <= .289, 'constants of the abstract')
# T=0, second pair of programs
z1, z2 = L['zero_temperature_1'], L['zero_temperature_2']
a, b = [float(re.search(r'm_3 >= ([0-9.]+)', z).group(1)) for z in (z1, z2)]; need(min(a, b) >= .145 and '$m_3\\ge0.145$' in tex, f'm_3: {a} and {b}')
def pick(z, name): return [float(x) for x in re.findall(name + r'[^\n]*? : m >= ([0-9.]+)', z)]
for name, text in (('staggered d=3', '$0.125$, $0.096$, $0.058$, $0.021$'), ('staggered d=2', '$0.029$, $0.015$'), ('easy plane S=1/2 d=3', '$0.128$ & $0.104$ & $0.088$ & $0.078$ & $0.057$ & $0.042$'), ('easy plane S=1/2 d=2', '$0.024$ & $0.008$')):
    p = [float(x) for x in re.findall(r'\$([0-9.]+)\$', text)]; need(text in tex and all(x <= min(u, v) for x, u, v in zip(p, pick(z1, name), pick(z2, name))), name + ': ' + text)
for d, text in ((2, '$0.541$ & $0.402$ & $0.288$ & $0.192$ & $0.109$'), (3, '$0.750$ & $0.624$ & $0.522$ & $0.437$ & $0.365$')):
    p = [float(x) for x in re.findall(r'\$([0-9.]+)\$', text)]
    for z in (z1, z2):
        q = [float(re.search(rf'easy plane S=1 d={d} del={e} : m >= ([0-9.]+)', z).group(1)) for e in ('0', '0.5', '1', '1.5', '2')]; need(text in tex and all(x <= y for x, y in zip(p, q)), f'S=1, d={d}: {q}')
f = [float(x) for x in re.findall(r'factor [<>]= ([0-9.]+)', z1)]; g = [float(x) for x in re.search(r'winding: ([0-9.]+) +([0-9.]+)', z2).groups()]; need(min(f[0], g[0]) >= .62 and max(f[1], g[1]) <= .54 and '0.62\\,c(T)' in tex and '0.54+o(1)' in tex, f'winding numbers {f} {g}')
# table of c(T)
t = [{float(a): float(b) for a, b in re.findall(r'T=([0-9.]+)[^\n]*?(?:c|c\(T\)|c_S) ?>= ?([0-9.]+)', L['temperature_%d' % k])} for k in (1, 2, 3)]
for k in (1, 2, 3): need('RESULT temperature_%d done' % k in L['temperature_%d' % k], f'temperature_{k}: last line')
head = [float(x) for x in re.findall(r'\$([0-9.]+)\$', re.search(r'\n\$T\$ &(.*)\\\\', tex).group(1))]; row = [float(x) for x in re.findall(r'\$([0-9.]+)\$', re.search(r'\n\$c\(T\)\\ge\$ &(.*)\\\\', tex).group(1))]
need(head == [.1, .2, .3, .5, .7, 1, 1.2, 1.3, 1.4, 1.45, 1.5, 1.55, 1.6, 1.61] and len(row) == 14, 'table of c(T): fourteen columns')
for T, v in zip(head, row): need(0 < v <= min(t[0][T], t[1][T]) and v - .001 < t[2][T] <= max(t[0][T], t[1][T]) + .0005, f'c({T}) >= {v}: {t[0][T]}, {t[1][T]}, third program {t[2][T]}')
need(all(x[1.61] > 0 for x in t) and 'up to $T=1.61$' in tex and 'for every $T$ with $0<T\\le1.61$' in tex, 'c(1.61) > 0 in all three programs; c does not increase, so all smaller T are covered')
need('$0.116$ at $T=0.5$ and $0.080$ at $T=1$' in tex and row[3] == .116 and row[5] == .080, 'values of c(T) in the abstract')
labels = re.findall(r'\\label\{([^}]*)\}', tex[tex.index(r'\section{Model and results}'):tex.index(r'\section{Gaussian domination')]); eq = [x for x in labels if x in ('HA', 'De', 'md', 'm3p', 'main', 'twist', 'epsmin', 'Deps', 'cT', 'idea')]; need(eq.index('epsmin') == 6 and eq.index('cT') == 8, 'equation numbers (2.7), (2.9) quoted by the programs')
lean = here.parent / 'lean'; lr = (lean / 'README.md').read_text(); ax = (lean / 'axioms.txt').read_text().replace('↑', ''); readme = (here.parent / 'README.md').read_text()
need(tex.count(r'\varphi^2L/400-7/20') == 2 and tex.count(r'L\ge10^6') == 2 and tex.count(r'\varphi^2/5000-1/(40L)') == 2 and tex.count(r'L\ge10^8') == 2, 'sentences on the Lean theorems, twice')
need(all('phi^2 L/400 - 7/20' in x and 'phi^2/5000 - 1/(40 L)' in x and 'L >= 10^8' in x and 'L >= 10^6' in x for x in (readme, lr)) and all(x in ax for x in ('Textbook.D.two_plane', 'Textbook.D.three_plane', 'φ ^ 2 / 5000 - 1 / (40 * L)', 'φ ^ 2 * L / 400 - 7 / 20')), 'the same numbers in README.md, lean/README.md and lean/axioms.txt')
for n_, st in (('two_plane', '+ φ ^ 2 / 5000 - 1 / (40 * L) ≤'), ('two_uniform', '+ φ ^ 2 / 5000 - 1 / (40 * L) ≤'), ('three_plane', '+ φ ^ 2 * L / 400 - 7 / 20 ≤'), ('three_uniform', '+ φ ^ 2 * L / 400 - 7 / 20 ≤')):
    m = re.search(rf'^@?Textbook\.D\.{n_} : .*?(?=^@?[A-Z\'])', ax, re.S | re.M); need(m and st in m.group(0) and ('10 ^ 8 ≤ L' if 'two' in n_ else '10 ^ 6 ≤ L') in m.group(0) and '|φ| ≤ Real.pi' in m.group(0), f'lean/axioms.txt: statement of {n_}')
need(all((lean / 'XYTwist' / (m + '.lean')).exists() for m in re.findall(r'`([A-Z][A-Za-z0-9]*)`', re.search(r'\| file in `XYTwist/`.*?\n\n', lr, re.S).group(0))), 'all modules named in lean/README.md are there')
# every even size: Theorem 2.4 and Section 8
e1, e2 = L['every_size_1'], L['every_size_2']; pr = {2: (.018, 2.2, .64270, .0029, .0006, .0186, .0015, .0208), 3: (.1, 4., .41692, .0066, .0006, .112, .042, .1178)}
need(r'\frac{\varphi^2L}{10}-\frac{4|\varphi|}L\quad(d=3)' in tex and r'\frac{9}{500}\varphi^2-\frac{11|\varphi|}{5L}\quad(d=2)' in tex and r'$\varphi^2L/10-4|\varphi|/L$ for $d=3$' in tex and r'$0.018\,\varphi^2-2.2\,|\varphi|/L$ for $d=2$' in tex and r'$(c,C)=(0.018,2.2)$, $(0.1,4)$' in tex, 'Theorem 2.4: the same constants in abstract, theorem and proof')
need('phi^2 L/10 - 4|phi|/L for d = 3' in readme and '0.018 phi^2 - 2.2|phi|/L for d = 2' in readme and 'less $2.2\\,|\\varphi|/L$ & $0.018$' in tex and 'less $4\\,|\\varphi|/L$ & $0.1$' in tex, 'Theorem 2.4: the same constants in README.md and in the table')
need('RESULT every_size_1 True' in e1 and 'CASE REFUSED d=3 c=0.12 C=4' in e1 and e2.count('NOT SHOWN') == 2 and e2.index('NOT SHOWN') > e2.index('controls, must be refused'), 'every size: both programs accept the theorem and refuse the controls')
beta = {2: .158, 3: .085}
for d, (c_, C_, I, bd, R_, b0, b1, lim) in pr.items():
    m = re.search(rf'CASE ALL OK d={d} c={c_:g} C={C_:g} beta={beta[d]:g}', e1); s = e1[e1.index(f'case d={d} c={c_:g} '):]; s = s[:s.index('CASE')]
    r1 = [tuple(map(int, x)) for x in re.findall(r'CERTIFIED all even (\d+)<=L<(\d+)', s)] + [(int(x), 0) for x in re.findall(r'CERTIFIED all even L>=(\d+)', s)]
    r2 = [(int(a), int(b) + 2) for a, b, n in re.findall(rf'RESULT g[12] d={d} L=(\d+)\.\.(\d+): .*?not shown (\d+)', e2) if n == '0'] + [(int(x), 0) for x in re.findall(rf'RESULT g3 d={d} L>=(\d+): .* OK', e2)]
    need(m and r1 == r2 and len(r1) == 3 and r1[0][0] == 2 and r1[0][1] == r1[1][0] and r1[1][1] == r1[2][0], f'd={d}: groups {r1} of both programs leave no gap')
    need(f'$L=2,4,\\dots,{r1[0][1] - 2}$' in tex and f'$L={r1[1][0]},{r1[1][0] + 2},\\dots,{r1[1][1] - 2}$' in tex and f'$L\\ge{r1[2][0]}$, $\\int B\\le{I:.5f}$' in tex, f'd={d}: the same groups in the table of Section 8')
    i1 = float(re.search(r'integral of B <= ([0-9.]+)', s).group(1)); g3 = re.search(rf'g3 d={d} L>=\d+: int B<=([0-9.]+) \(mesh \d+\) boundary<=([0-9.]+) J<=[0-9.]+ near<=(\S+) far<=(\S+)', e2); i2, bnd, near, far = map(float, g3.groups())
    need(max(i1, i2) <= I and bnd <= bd and near + far <= R_, f'd={d}: integral of B {i1} and {i2}, boundary {bnd}, R {near + far:.1e}')
    br = lambda Y: .5 - d * beta[d] - Y * Y / (8 * beta[d]); Y0 = (I + bd) / 2**.5 + R_; w = [br(Y0) - 1e-5, br(Y0 + 8**.5 * c_ / C_ * (1 + 1e-5)) - 1e-5]
    line = {2: f'For $d=2$, $L\\ge4000$: $\\int B\\le{I:.5f}$, the $8\\Sigma/L^2$ of (d) is at most ${bd}$ and $R\\le{R_}$, so the bracket is at least ${b0}$ at $v=0$ and at least ${b1}$ at $v=c/C$.', 3: f'For $d=3$, $L\\ge600$: ${I:.5f}$, ${bd}$, ${R_}$, and the bracket is at least ${b0:.3f}$ and ${b1:.3f}$.'}[d]
    need(line in tex, f'd={d}: the sentence with the four numbers')
    need(w[0] >= b0 and w[1] >= b1 and f'{b0}' in tex and f'{b1}' in tex, f'd={d}: the case of all large L by hand: brackets {w[0]:.5f} and {w[1]:.5f}')
    need(float(re.search(rf'floating point d={d}: .* limit of the bracket ([0-9.]+)', e1).group(1)) == lim and f'{lim}' in tex, f'd={d}: limit of the bracket {lim}')
    w1 = int(re.search(r'all momenta: .*? at L=(\d+)', s).group(1)); w2 = int(re.search(rf'RESULT g1 d={d} .*?\(L=(\d+), phi=3\.1416\)', e2).group(1)); need(w1 == w2 == {2: 40, 3: 4}[d], f'd={d}: smallest margin at phi = pi, L = {w1}')
    pos = min(x for x in range(2, 100, 2) if c_ * 3.14159265**2 * x**(d - 2) > C_ * 3.14159265 / x); need(pos == {2: 40, 3: 4}[d] and '$0.09\\,\\varphi^2L-400/V$' in tex and '$0.015\\,\\varphi^2-404/V$' in tex and 16 / (4 * .01) <= 400 + 1e-9 and 2.2**2 / (4 * .003) <= 404, f'd={d}: at phi = pi the bound is positive from L = {pos} on')
need(40 * .1 <= 4 + 1e-12 and 122 * .018 <= 2.2 and '$40/L^2$ for $d=3$ and above about $122/L$ for $d=2$' in tex, 'smallest twists of Theorem 2.4')
m = re.search(r'all T in \(0,1.45\], (\d+) intervals: c\(T\) >= ([0-9.]+), .*?integral >= ([0-9.]+)', L['simpler_form_1']); need(m and float(m.group(2)) > 0 and float(m.group(3)) > 0 and 'still gives positive constants for all $T\\le1.45$' in tex, 'simpler form, all T in (0,1.45]: first program')
m = re.search(r'bracket\(T=1.45, beta=.05\).*?>= ([0-9.]+)', L['simpler_form_2']); need(m and float(m.group(1)) > 0 and 'RESULT simpler_form_2 done' in L['simpler_form_2'] and re.search(r'covered=True, \d+ rectangles', L['simpler_form_2']), 'simpler form: second program, bracket at T=1.45 positive, region of (T, eps) covered')
need('largest ratio 0.999998' in L['tests_lemma'] and '$0.999998$' in tex and 'min P(w) = -0.710' in L['tests_winding'] and '$-0.71$' in tex, 'tests of Section 11 quoted in the paper')
xy = [float(x) for x in re.findall(r"XY all \(A,h\) ([0-9.]+)", L['tests_constant'])]; fe = [float(x) for x in re.findall(r"isotropic ferromagnet ([0-9.]+)", L['tests_constant'])]
need(len(xy) == 5 and max(xy) <= 1, f'needed constant for the XY model at most {max(xy):.3f}'); need(min(fe) > 1.05, f'control ferromagnet at least {min(fe):.2f}')
pts = [(float(a), float(b)) for a, b in re.findall(r"4x4 phi ([0-9.]+) XY dE ([0-9.]+)", L['tests_energy'])]
need(len(pts) == 8, 'eight twists on the 4 x 4 torus')
for a, b in pts: need(.036 * a * a <= b <= .3062 * a * a + 1e-3 and f'({a:.4f},{b:.4f})' in tex, f'point ({a:.4f},{b:.4f}) of the figure')
# numbers that are printed in several places
fac = re.findall(r'(0\.\d+)\\,c\(T\)', tex); need(len(fac) >= 4 and set(fac) == {'0.62'}, f'factor 0.62 at all {len(fac)} places')
need('$d=2$ & $0.036$ & $0.2696$ & $0.307$' in tex and '$d=3$ & $0.145$ & about $0.26$ & $0.289$' in tex, 'table for T=0')
one_ = dict(zip(head, row))[1]; need(f'for example ${2 * one_:.3f}$ at $T=1$' in tex, f'2 c(1) = {2 * one_:.3f}')
need([float(x) for x in re.findall(r'[0-9.]+', re.search(r'\| c\(T\) at least \|(.*)', readme).group(1))] == row, 'table of c(T) in README.md')
need('[0.036, 0.307]' in readme and '[0.145, 0.289]' in readme, 'constants for T=0 in README.md')
top = f'{max(head):g}'; need(f'every temperature up to $T={top}$' in tex and f'between $T={top}$ and the critical' in tex and f'at ${top}<T<T_c$' in tex and f'T <= {top}' in readme and f'between {top} and' in readme, f'largest temperature {top} in abstract, Section 2.5 and README.md')
per = float(re.search(r'reaches (?:about )?\$(\d+)\$ per cent', tex).group(1)); need(abs(per - 100 * max(head) / 2.0169) < .6, f'{per:g} per cent of the critical temperature')
print('RESULT check_paper', 'FAILED' if bad else 'passed'); sys.exit(1 if bad else 0)
