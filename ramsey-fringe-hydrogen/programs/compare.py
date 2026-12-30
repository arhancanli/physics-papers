# Compares stored or new outputs with the numbers printed in the paper.  usage: python3 -I -B compare.py LOGDIR [PAPER.tex]      exit code 0: everything agrees
import glob, os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); L = sys.argv[1]; tex = open(sys.argv[2] if len(sys.argv) > 2 else glob.glob(os.path.join(here, '..', '*.tex'))[0]).read(); bad = count = 0
def rd(n):
    s = open(os.path.join(L, n+'.log')).read(); ok(n+' finished', 'RESULT done' in s and 'BAD' not in s and 'Traceback' not in s); return s
def ok(name, cond, info=''):
    global bad, count
    count += 1
    if not cond: bad += 1; print('WRONG:', name, info)
num = lambda s: float(re.sub(r'\\cdot10\^\{(-?\d+)\}', r'e\1', s.replace('$', '').strip()))
# the table: every printed bound must be above, every slope below both programs, and not by more than 3 per cent
A, B = rd('bound_mp'), rd('bound_arb'); T = {}
for l in tex.splitlines():
    m = re.match(r'^(A|A1|A2|B|C|D|E): .*?& (.*?)\\\\$', l)
    if m: T[m[1]] = [num(x) for x in m[2].split('&')[-4:]]
ok('seven rows in the table', len(T) == 7, T)
for r, t in T.items():
    m = re.search(r'^%s .*\n(?:   parts.*\n)' % r+r'   eps_P <= ([\d.e+-]+), slope >= ([\d.]+) T, centre error <= [\d.e+-]+ rad/s = ([\d.e+-]+) Hz = ([\d.e+-]+) of w0', A, re.M); a = m and [float(x) for x in m.groups()]
    n = re.search(r'^%s eps_P ([\d.e+-]+) slope/T ([\d.]+) shift ([\d.e+-]+) rad/s = ([\d.e+-]+) w0' % r, B, re.M); b = n and [float(x) for x in n.groups()]
    ok('row %s found' % r, a and b)
    if not (a and b): continue
    for q, x in (('program 1', (a[0], a[1], a[3], a[2])), ('program 2', (b[0], b[1], b[3], b[2]/6.283185307))):
        ok('row %s %s error' % (r, q), x[0] <= t[0] <= 1.03*x[0], (x[0], t[0])); ok('row %s %s slope' % (r, q), .97*x[1] <= t[1] <= x[1], (x[1], t[1])); ok('row %s %s bound' % (r, q), x[2] <= t[2] <= 1.03*x[2], (x[2], t[2])); ok('row %s %s Hz' % (r, q), x[3] <= t[3] <= 1.06*x[3], (x[3], t[3]))
# Theorem B
f = re.search(r'0\.0116\+0\.0613', tex); g = re.search(r'^A eps.*\(a\) ([\d.]+) \+ ([\d.]+)', B, re.M); ok('fringe', f and float(g[1]) <= .0116 and float(g[2]) <= .0613, g and g.groups())
m = re.search(r'^A3 .*\n.*\n.*fringe error ([\d.]+) at half height, ([\d.]+) at the centre', A, re.M); ok('fringe, program 1', m and float(m[1]) <= .0116+.0613 and float(m[2]) <= .0116, m and m.groups())
ok('rad/s', float(re.search(r'^A eps.*shift ([\d.e+-]+) rad/s', B, re.M)[1]) <= 7.30e-3 and r'7.30\cdot10^{-3}' in tex); ok('strength', 'b1 2.843e-07 T' in A and r'0.2843\uT' in tex); ok('Zeeman', 'Z = 0.06970 rad/s = 7.8093e-12' in A and r'7.81\cdot10^{-12}' in tex)
# the parts of the error
parts = dict(re.findall(r'(\w+) ([\d.]+e-\d+)', re.search(r'^    BS .*?\|', B, re.M)[0]))
for q, t in dict(BS=r'\eta_{\mathrm{BS}}&=.*?=([\d.]+)\\cdot10^{(-\d+)}', static=r'2n_0\ab\delta\Tt}{\omo}=([\d.]+)\\cdot10^{(-\d+)}', perp=r'2\eta_{\mathrm{BS}}\Bigr]=([\d.]+)\\cdot10^{(-\d+)}', weyl=r'(k^2j_0+l_2)\Tt\bigr]=([\d.]+)\\cdot10^{(-\d+)}', recoil=r'\frac{2D_0}v\Bigr]=([\d.]+)\\cdot10^{(-\d+)}', second=r'\sum I_a^2\bigr)\Bigr]=([\d.]+)\\cdot10^{(-\d+)}',
                 third=r'\eta_{(3)}&=\tau^2(2J_\perp+J_z)^2=([\d.]+)\\cdot10^{(-\d+)}', osc=r'\eta_{\mathrm{osc}}=([\d.]+)\\cdot10^{(-\d+)}', ends=r'g_2^{\mathrm{end}}=([\d.]+)\\cdot10^{(-\d+)}', atom=r'\eta_{\mathrm{at}}=([\d.]+)\\cdot10^{(-\d+)}', atomend=r'2\mathsf c\,\mathsf q=([\d.]+)\\cdot10^{(-\d+)}').items():
    p = ''.join(x if i % 2 else re.escape(x) for i, x in enumerate(re.split(r'(\(\[\\d\.\]\+\)|\(-\\d\+\)|\\\\cdot10\^\{|\.\*\?)', t))); p = p.replace(r'\\cdot10^{', r'\\cdot10\^\{')
    m = re.search(p, tex, re.S); v = float(m[1]+'e'+m[2]) if m else 0; ok('part '+q, m and abs(v-float(parts[q])) <= .06*v, (v, parts[q]))
# controls
c = rd('controls'); E = {k: float(x) for k, x in re.findall(r'^   (.*?) +[\d.]+ ([-+\d.e]+)$', c.split('B. ')[0], re.M)}
for k, x in E.items(): ok(k, (abs(x) > 5e-2) if k.startswith('CONTROL') else abs(x) < 1.0001e-14, x)
ok('six evenness lines', len(E) == 6, E); ok('0.18 and 0.058', abs(abs(E.get('CONTROL S + z to z', 0))-.18) < .005 and abs(E.get('CONTROL second zone with the phase 0.5', 0)-.058) < .001)
S = [float(x) for x in re.findall(r'([-+]\d\.\d+e-\d+)$', c.split('B. ')[1].split('C. ')[0], re.M)]; ok('five sizes', len(S) == 6 and abs(S[0]-1.1e-12) < .03e-12 and abs(S[1]-7.5e-12) < .06e-12 and abs(S[2]/S[1]-2) < .01 and abs(S[3]+6.2e-13) < .06e-13 and abs(S[4]-4.9e-13) < .06e-13, S)
V = [[float(x) for x in re.findall(r'([-+]\d\.\d+e-\d+)', l)] for l in c.split('C. ')[1].splitlines() if l.startswith('   v =')]
ok('shifts without dB', [round(v[3]*1e13, 2) for v in V] == [1.20, 1.13, 1.08], V); ok('formula of 1963', [round(v[4]*1e13, 2) for v in V] == [1.19, 1.11, 1.06], V)
ok('+1 nT', 1.86 <= round(min(v[0] for v in V)*1e13, 2) and round(max(v[0] for v in V)*1e13, 2) <= 1.99, V); ok('-1 nT', .30 <= round(min(v[1] for v in V)*1e13, 2) and round(max(v[1] for v in V)*1e13, 2) <= .43, V)
# motion: prediction recoil + Weyl term, summed here again
o = re.findall(r'\(recoil ([-\d.e]+) ([-\d.e]+), Weyl ([-\d.e]+) ([-\d.e]+)\) \| odd parts ([-\d.e]+)', rd('motion')); ok('three cases', len(o) == 3)
for (a1, a2, b1, b2, q), (s1, s2) in zip([[float(x) for x in y] for y in o], ((1.918e-4, 1.914e-4), (.838e-4, .832e-4), (.334e-4, .331e-4))): p = a1+b1-a2-b2; ok('odd part', abs(q-s1) < .006e-4 and abs(p-s2) < .03e-4 and abs(p/q-1) < .04, (p, q))
k = rd('check'); ok('checks', k.count(' ok') == 31, k.count(' ok')); ok('own value', 'eps_P 2.090e-06' in k and r'2.09\cdot10^{-6}' in tex)
x = [float(v)*1e13 for v in re.findall(r'= ([-\d.e]+) of w0', rd('fullfield'))]; ok('full field', len(x) == 4 and all(.95 < v < 1.25 for v in x), x)
print('%d comparisons, %d wrong' % (count, bad)); sys.exit(1 if bad else 0)
