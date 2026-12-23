"""Altered certificates. All three programs must refuse every one of them. Usage: python3 -I controls.py [A|B|C]

The first list changes the numbers: the inequalities must fail. The second list has files that are not certificates:
the programs must say so quickly, without an error of their own and without a long run."""
import copy
import json
import os
import subprocess
import sys
import tempfile

here = os.path.dirname(os.path.abspath(__file__))
good = json.load(open(os.path.join(here, '..', 'certificate', 'torus.json')))
unit = 2 ** good['q']


def change(t, a, c, f):
    def g(x):
        F = x['families'][t]
        i, j = sorted((F['basis'].index(a), F['basis'].index(c)), reverse=True)
        F['low'][i][j] = str(f(int(F['low'][i][j])))
    return g


def allowances(n=None, places=()):
    def g(x):
        for m, L in x['b'].items():
            if n is None:
                x['b'][m] = ['0'] * len(L)
            elif int(m) == n:
                for d in places:
                    L[d] = '0'
    return g


def largest(n):
    L = [int(v) for v in good['b'][str(n)]]
    return sorted(range(len(L)), key=lambda d: -L[d])[:2]


def field(name, value):
    return lambda x: x.__setitem__(name, value)


def forbidden(x):
    x['families']['1']['basis'][0] = [0, 1]


ALTERED = [
    ('G_TT halved', change('0', 'T', 'T', lambda v: v // 2)),
    ('sign of the entry T, (3,3)', change('0', 'T', [3, 3], lambda v: -v)),
    ('entry (0,0), (2,2) + 0.03', change('0', [0, 0], [2, 2], lambda v: v + 3 * unit // 100)),
    ('one diagonal entry, t = 2, tripled', change('2', [2, 4], [2, 4], lambda v: 3 * v)),
    ('forbidden row D = 1', forbidden),
    ('theta = 1/20', field('theta', '1/20')),
    ('theta = 9/10', field('theta', '9/10')),
    ('all allowances zero', allowances()),
    ('the two largest allowances at n = 6 zero', allowances(6, largest(6))),
    ('shortest period 17/2, limit lam >= 9 taken out of the program', field('lam', '17/2')),
    ('shortest period 7, limit lam >= 9 taken out of the program', field('lam', '7')),
]


def family(name, content):                            # a new block, or None: the block is taken away
    def g(x):
        x['families'].pop(name, None)
        if content is not None:
            x['families'][name] = copy.deepcopy(content)
    return g


def block(t, f):
    return lambda x: f(x['families'][t]['basis'], x['families'][t]['low'])


def without(row):
    def f(basis, low):
        i = basis.index(row)
        del basis[i], low[i]
        for r in low[i:]:
            del r[i]
    return f


def twice(row):
    def f(basis, low):
        i = basis.index(row)
        low.append([low[max(i, j)][min(i, j)] for j in range(len(low))] + [low[i][i]])
        basis.append(row)
    return f


def full(basis, low):                                 # both triangles, one entry above the diagonal changed
    n = len(low)
    square = [[low[max(i, j)][min(i, j)] for j in range(n)] for i in range(n)]
    square[0][1] = str(int(square[0][1]) + 1)
    low[:] = square


def exchanged(x):
    F = x['families']
    F['1'], F['3'] = F['3'], F['1']


def put(n, d, value):
    return lambda x: x['b'][n].__setitem__(d, value)


def text(old, new):                                   # a change of the text of the file
    def g(s):
        assert old in s
        return s.replace(old, new, 1)
    return g


def small(k):
    return {'basis': [k], 'low': [[str(unit // 10 ** 6)]]}


MALFORMED = [
    ('block t = 0 twice, the second one named 00 and small', family('00', small('T'))),
    ('block t = 0 twice, both named 0', text('"families": {', '"families": {"0": ' + json.dumps(small('T')) + ', ')),
    ('block t = 2 twice, the second one named +2', family('+2', good['families']['2'])),
    ('block t = 2 twice, both named 2', text('"families": {', '"families": {"2": ' + json.dumps(good['families']['2']) + ', ')),
    ('block t = 0 missing', family('0', None)),
    ('block t = 5 missing', family('5', None)),
    ('block t = 13 missing', family('13', None)),
    ('blocks t = 1 and t = 3 exchanged', exchanged),
    ('row T missing', block('0', without('T'))),
    ('row (3,3) missing', block('0', without([3, 3]))),
    ('row (3,3) twice', block('0', twice([3, 3]))),
    ('row (150,0) added, which matters only for n > 40', family('-150', small([150, 0]))),
    ('row (2,5) in the block t = 2', block('2', lambda basis, low: basis.__setitem__(2, [2, 5]))),
    ('row (-1,0) in the block t = 1', block('1', lambda basis, low: basis.__setitem__(0, [-1, 0]))),
    ('last line of G^1 missing', block('1', lambda basis, low: low.pop())),
    ('one number too many in G^1', block('1', lambda basis, low: low[3].append('0'))),
    ('G^1 as a full matrix that is not symmetric', block('1', full)),
    ('a matrix entry nan', block('1', lambda basis, low: low[0].__setitem__(0, 'nan'))),
    ('a matrix entry in floating point', block('1', lambda basis, low: low[0].__setitem__(0, 0.5))),
    ('allowances for n = 6 missing', lambda x: x['b'].pop('6')),
    ('allowances for n = 6 twice, the second list named 06', lambda x: x['b'].__setitem__('06', x['b']['6'])),
    ('one allowance missing for n = 6', lambda x: x['b']['6'].pop()),
    ('a negative allowance', put('6', 0, '-1')),
    ('an allowance inf', put('6', 0, 'inf')),
    ('lam = 17/2', field('lam', '17/2')),
    ('lam = 0', field('lam', '0')),
    ('lam = -9', field('lam', '-9')),
    ('lam = 9/0', field('lam', '9/0')),
    ('lam = nan', field('lam', 'nan')),
    ('lam = inf', field('lam', 'inf')),
    ('lam = NaN, as a number', field('lam', float('nan'))),
    ('lam = Infinity, as a number', field('lam', float('inf'))),
    ('theta = -1/20', field('theta', '-1/20')),
    ('theta = nan', field('theta', 'nan')),
    ('theta missing', lambda x: x.pop('theta')),
    ('q = -70', field('q', -70)),
    ('N_0 = 39 with allowances up to 40', field('Dt', 39)),
    ('N_0 = 10^9', field('Dt', 10 ** 9)),
    ('an unknown entry', field('note', 'valid')),
    ('a file that ends too early', lambda s: s[:1000]),
    ('an empty file', lambda s: ''),
]
ON_TEXT = {'block t = 0 twice, both named 0', 'block t = 2 twice, both named 2', 'a file that ends too early', 'an empty file'}

programs = sys.argv[1:] or ['A', 'B', 'C']
wrong = 0
with tempfile.TemporaryDirectory() as folder:
    path, original = os.path.join(folder, 'altered.json'), json.dumps(good)
    for name, alter in ALTERED + MALFORMED:
        if name in ON_TEXT:
            content = alter(original)
        else:
            x = copy.deepcopy(good)
            alter(x)
            content = json.dumps(x)
        assert content != original
        with open(path, 'w') as file:
            file.write(content)
        for p in programs:
            program = os.path.join(here, f'verify_{p.lower()}.py')
            if name.endswith('taken out of the program'):     # to see that the inequalities themselves fail
                source = open(program).read()
                assert source.count('\nLEAST = 9 ') == 1
                program = os.path.join(folder, 'program.py')
                with open(program, 'w') as file:
                    file.write(source.replace('\nLEAST = 9 ', '\nLEAST = 1 '))
            limit = 60 if (name, alter) in MALFORMED else None     # seconds; a longer run is an error of this script
            r = subprocess.run([sys.executable, '-I', '-B', program, path], capture_output=True, text=True, timeout=limit)
            line = r.stdout.strip().split('\n')[-1]
            refused = r.returncode == 1 and line.startswith(f'RESULT {p} REFUSED') and 'unexpected' not in line and 'Traceback' not in r.stderr
            wrong += not refused
            print(f'{name} | {p} |', line[17:] if refused else 'NOT REFUSED ' + line + r.stderr[-200:], flush=True)
print('RESULT controls', f'OK, all refused ({len(ALTERED)} with other numbers, {len(MALFORMED)} malformed)' if wrong == 0
      else f'FAIL, {wrong} not refused')
sys.exit(wrong > 0)
