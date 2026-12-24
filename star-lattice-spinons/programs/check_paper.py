# Reads the logs, compares the two programs with each other and all numbers of Section 11 with the paper. Usage: check_paper.py TEX LOGFOLDER
import re, sys
tex = open(sys.argv[1]).read(); L = sys.argv[2]+'/'; bad = 0
def ok(name, cond):
    global bad; bad += not cond; print('ok  ' if cond else 'FAIL', name)
def energies(f):
    t = open(L+f).read(); r = re.search(r'energy of the pair (\d+\.\d+)', t); p = [float(x) for x in re.findall(r'<P_g> = (\d\.\d+)', t)]
    assert '(incomplete)' not in t; return float(r.group(1)), p, [float(x) for x in re.findall(r'norm\^2 (\d+\.\d+)', t)]
def compare(E1, E2): return abs(E1[0]-E2[0]) < 2e-6 and max(abs(a-b) for a, b in zip(sorted(E1[1]), sorted(E2[1]))) < 2e-6
rows = [('one_3x3_d3.log', 'two_3x3_d3.log', '54$ & $3$ & $5.431$'), ('one_3x3_d4.log', 'two_3x3_d4.log', '54$ & $4$ & $5.437$'), ('one_3x4_d3.log', None, '72$ & $3$ & $5.431$')]
for f1, f2, s in rows:
    E1 = energies(f1); m = re.search(re.escape(s)+r' & \$(0\.\d+)\$ to \$(0\.\d+)\$', tex)
    ok(f'{f1}: six faces, sum {E1[0]:.6f}', len(E1[1]) == 6 and abs(sum(E1[1])-E1[0]) < 5e-6)
    ok(f'{f1}: energy and range as in the table', m is not None and s.endswith(f'{E1[0]:.3f}$') and (m.group(1), m.group(2)) == (f'{min(E1[1]):.4f}', f'{max(E1[1]):.4f}'))
    if f2:
        E2 = energies(f2); ok(f'{f2}: agrees with program one', compare(E1, E2))
        ok('control: a change of one value by 1e-5 is noticed', not compare(E1, (E2[0], [E2[1][0]+1e-5]+E2[1][1:], E2[2])))
t = open(L+'moments_3x3_d3.log').read(); g = lambda p: float(re.search(p, t).group(1))
own, all_, qq, norm = g(r'd=0\s+sum of <Sq\.Sx> over the triangles (-?\d+\.\d+)'), g(r'sum over spins=(-?\d+\.\d+)'), g(r"<Sq\.Sq'>=(-?\d+\.\d+)"), g(r'norm2 (\d+\.\d+)')
ok(f'moment: own triangle {own:.4f}, others {all_-own:.4f}, second reference {qq:.4f}', f'={own:.4f}$' in tex and f'give ${all_-own:.4f}$' in tex and f"q'}}}}={qq:.4f}$" in tex and '99.5$ per cent' in tex and round(100*own/-0.75, 1) == 99.5)
ok('sum rule: total spin zero', abs(all_+0.75+qq) < 1e-6); ok('norm agrees with program one', abs(norm-energies('one_3x3_d3.log')[2][0]) < 1e-3)
ok('576 coverings', 'coverings 576' in t and '$576$ coverings' in tex)
t = open(L+'defect_triangle.log').read(); ok('triangle with an unpaired spin: eigenvalues 3/4 and 3/2', 'RESULT odd 6 eigenvalues [0.75 1.5 ]' in t)
t = open(L+'labels.log').read(); ok('labels: 28 of 32 for one hexagon at distance 2 or 3, all for the larger patch', t.count('(28, 32)') == 3 and t.count('(32, 32)') == 3 and all(a == b for a, b in re.findall(r'all faces at both.*\((\d+), (\d+)\)', t)) and '$28$ of the $32$' in tex)
print('ALL CHECKS OK' if not bad else f'{bad} CHECKS FAILED'); sys.exit(bad > 0)
