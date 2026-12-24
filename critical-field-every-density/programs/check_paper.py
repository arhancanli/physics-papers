"""Compares the logs with the numbers printed in Section 11 of the paper.
usage: check_paper.py FOLDER [reference|new|control]
Every program must have ended with RESULT PASS. Kinds: '=' the number of the paper is the rounded number of the log (in a new run: within
1 per cent); '<' the log is at most the number of the paper; '>' at least.
The text of the paper must contain the quoted piece. "control" changes one number of the paper and must be refused."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); folder = sys.argv[1]; mode = sys.argv[2] if len(sys.argv) > 2 else 'reference'
CHECKS = [
 ('one_descent', 'attraction_triangle', '=', '-0.6728', 'is $-0.6728$ on the triangle'),
 ('one_descent', 'attraction_ring4', '=', '-1.0971', '$-1.0971$ on the ring with four sites for an attraction $w=1$'),
 ('one_descent', 'potentials_bond', '=', '-0.8284', '$-0.8284$ for the different potentials'),
 ('one_descent', 'repulsion_K33', '=', '-0.8990', '$-0.8990$ for the exchange of the copies and a repulsion $w=10$'),
 ('one_descent', 'repulsion_star', '=', '-0.2136', '$-0.2136$ and $-0.0464$ for the two stars'),
 ('one_descent', 'repulsion_star_weak', '=', '-0.0464', '$-0.2136$ and $-0.0464$ for the two stars'),
 ('two_copies', 'attraction_triangle', '=', '-0.6728', 'is $-0.6728$ on the triangle'),
 ('two_copies', 'attraction_ring4', '=', '-1.0971', '$-1.0971$ on the ring with four sites for an attraction $w=1$'),
 ('two_copies', 'potentials_bond', '=', '-0.8284', '$-0.8284$ for the different potentials'),
 ('two_copies', 'repulsion_K33', '=', '-0.8990', '$-0.8990$ for the exchange of the copies and a repulsion $w=10$'),
 ('two_copies', 'repulsion_star', '=', '-0.2136', '$-0.2136$ and $-0.0464$ for the two stars'),
 ('two_copies', 'repulsion_star_weak', '=', '-0.0464', '$-0.2136$ and $-0.0464$ for the two stars'),
 ('one_inequalities', 'control_10m', '=', '-12.97', 'the inequality fails by $12.97$'),
 ('two_controls', 'control_15', '<', '-1.39', 'the violation is at least $1.39$'),
 ('one_descent', 'worst', '>', '-1e-13', 'never more than $10^{-13}$ below'), ('two_copies', 'worst', '>', '-1e-13', 'never more than $10^{-13}$ below'),
 ('two_copies', 'trace', '<', '1', 'below $1$ in all trials of both sets'),
 ('one_inequalities', 'logratio', '<', '0', 'below $1$ in all trials of both sets'),
 ('one_interactions', 'bond', '=', '-0.56', '$-0.56$ for the bond with attraction $w=1$'),
 ('one_interactions', 'cube_10', '=', '-0.58', '$-0.58$ for the cube and'), ('one_interactions', 'torus4x4_10', '=', '-4.91', '$-4.91$ for the $4\\times4$ torus with repulsion $w=10$'),
 ('one_inequalities', 'margin', '>', '0.028', 'every margin is above $0.028$'), ('one_inequalities', 'identity', '<', '1e-12', 'holds to $10^{-12}$'),
 ('two_comparison', 'margin_without_eps', '>', '-1e-7', 'even without the error term'),
 ('two_controls', 'factor_one', '>', '-1e-6', 'With the factor $1$, which is \\eqref{gd}, a search over the states found no violation'),
 ('two_comparison', 'identities', '<', '1e-10', 'to $10^{-10}$'), ('two_comparison', 'ratio', '<', '4.9', 'at most $4.9$'),
 ('one_reference', 'formula', '<', '1e-12', 'holds to $10^{-12}$ on five graphs'), ('one_reference', 'bond', '=', '4.0000', 'is $4.0000$; with $3.9$ in the place of $4$'),
 ('one_reference', 'ratio', '<', '0.39', 'at most $0.39$ times the bound'), ('one_reference', 'cases', '=', '31', 'in $31$ cases'),
 ('one_boxes', 'covering', '<', '0.21', 'at most $0.21$'), ('two_controls', 'covering', '<', '0.21', 'at most $0.21$'),
 ('one_boxes', 'hodge', '>', '4', 'by a factor of $4$ or more'), ('two_controls', 'hodge', '>', '4', 'by a factor of $4$ or more'),
]
bad = 0; vals = {}
for n in sorted({c[0] for c in CHECKS}):
    p = os.path.join(folder, n+'.log'); t = open(p).read() if os.path.exists(p) else ''
    if not re.search(r'^RESULT PASS', t, re.M) or re.search('FAIL|Traceback', t): print('no passed log for', n); bad += 1
    for k, v in re.findall(r'^VALUE (\S+) (\S+)$', t, re.M): vals[n, k] = float(v)
squeeze = lambda s: re.sub(r'\s+', ' ', s)
tex = os.path.join(here, '..', 'critical-field-every-density.tex'); text = squeeze(open(tex).read()) if os.path.exists(tex) else None
if text is None: print('the source of the paper is missing'); bad += 1
for i, (n, k, kind, num, piece) in enumerate(CHECKS):
    x = float(num)*(1.5 if mode == 'control' and i == 2 else 1); v = vals.get((n, k))
    if v is None: ok = False
    elif kind == '=':
        d = len(num.split('.')[1]) if '.' in num else 0; ok = abs(v-x) <= (.01*abs(x) if mode == 'new' else .5001*10**-d)
    else: ok = v <= x+1e-12 if kind == '<' else v >= x-1e-12
    if text is not None and squeeze(piece) not in text: ok = False; print('not in the paper:', piece)
    bad += not ok; print(('ok  ' if ok else 'BAD ')+f'{n}.{k}: log {v}, paper {kind} {num}')
print('RESULT', 'FAIL' if bad else 'PASS', f'{len(CHECKS)} numbers compared'); sys.exit(1 if bad else 0)
