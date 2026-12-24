"""Compares the logs with the numbers printed in the paper (Table 2, Sections 2.3 and 14).
usage: check_paper.py FOLDER [reference|new|control]
Every program must have ended with RESULT PASS. Kinds: '=' the number of the paper is the rounded number of the log (in a new run: within 2 per cent);
'<' the log is at most the number of the paper; '>' at least. The text of the paper must contain the quoted piece.
"control" changes one number of the paper and must be refused."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); folder = sys.argv[1]; mode = sys.argv[2] if len(sys.argv) > 2 else 'reference'
CHECKS = [
 ('one_crowding', 'occupation', '<', '0.94', '$0.94$ times the bound of Lemma'), ('two_crowding', 'occupation', '=', '0.94', '$0.94$ times the bound of Lemma'),
 ('one_crowding', 'share', '<', '0.52', 'at most $0.52$ of the constant $\\Cs$'), ('two_crowding', 'share', '<', '0.52', 'at most $0.52$ of the constant $\\Cs$'),
 ('one_crowding', 'control_C', '=', '-2.26', 'by $2.26$ and $2.33$'), ('two_crowding', 'control_C', '=', '-2.33', 'by $2.26$ and $2.33$'),
 ('one_copies', 'two_states', '<', '0.22', 'at most $0.22$ times the left side'), ('two_comparison', 'two_states', '<', '0.22', 'at most $0.22$ times the left side'),
 ('two_comparison', 'theorem', '<', '0.0075', 'at most $0.0075$ times'), ('one_crowding', 'quotient', '>', '133.4', 'at most $0.0075$ times'),
 ('one_measurement', 'coherent', '>', '133.4', 'at most $0.0075$ times'),
 ('one_copies', 'control_factor5', '=', '-0.12', 'violates it by $0.12$'), ('two_comparison', 'control_factor', '=', '-0.26', 'violates it by $0.26$ times the left side'),
 ('one_crowding', 'control_factor', '=', '-0.39', 'without $\\varepsilon$ fails by $0.39$'),
 ('one_copies', 'E', '>', '-1e-12', 'never more than $10^{-12}$ below'), ('two_copies', 'E', '>', '-1e-12', 'never more than $10^{-12}$ below'),
 ('one_copies', 'Z', '>', '-1e-11', 'the traces satisfied Lemma~\\ref{lem:copies} up to rounding'), ('two_copies', 'Z', '<', '1e-11', 'the traces satisfied Lemma~\\ref{lem:copies} up to rounding'),
 ('one_copies', 'control_potentials', '=', '-0.64', 'lower the energy by $0.64$'), ('two_copies', 'control_norm', '<', '-0.09', 'lower it by at least $0.09$'),
 ('one_measurement', 'formula', '<', '1e-5', 'up to a relative error of $10^{-5}$'), ('two_measurement', 'formula', '<', '1e-5', 'up to a relative error of $10^{-5}$'),
 ('one_measurement', 'cost', '<', '0.65', 'at most $0.65$ of the bound'), ('two_measurement', 'cost', '<', '0.65', 'at most $0.65$ of the bound'),
 ('one_measurement', 'control_cost', '<', '0', 'Without the term with $U$ the bound fails'), ('two_measurement', 'control_cost', '<', '0', 'Without the term with $U$ the bound fails'),
 ('one_copies', 'L2', '<', '0.77', 'at most $0.77$ times the right side'), ('one_copies', 'control_half', '<', '0', 'with half of the right side \\eqref{L2} fails'),
 ('two_measurement', 'operation', '>', '0', 'never led below twice the ground state energy'), ('two_measurement', 'second', '<', '1e-4', 'they agree with the second-order expression'),
 ('one_range', 'smallest', '=', '0.126', 'at least $0.126$ and $0.127$'), ('two_range', 'smallest', '=', '0.127', 'at least $0.126$ and $0.127$'),
 ('one_range', 'smallest', '>', '0.12', 'at least $0.12$ for $U=1$, $5$, $10$ and $21.5$'), ('two_range', 'smallest', '>', '0.12', 'For the values $0.12$ in Section'),
]
bad = 0; vals = {}; logs = {}
for n in sorted({c[0] for c in CHECKS}):
    p = os.path.join(folder, n+'.log'); t = logs[n] = open(p).read() if os.path.exists(p) else ''
    if not re.search(r'^RESULT PASS', t, re.M) or re.search('FAIL|Traceback|NOT proved|proved: False', t):
        print('no passed log for', n); bad += 1
    for k, v in re.findall(r'^VALUE (\S+) (\S+)$', t, re.M):
        vals[n, k] = float(v)
squeeze = lambda s: re.sub(r'\s+', ' ', s)
tex = os.path.join(here, '..', 'bose-hubbard-critical-field.tex'); text = squeeze(open(tex).read()) if os.path.exists(tex) else ''
if not text:
    print('the source of the paper is missing'); bad += 1
row = '$\\varrho_*\\ge$&$3/64$&$0.0435$&$0.0335$&$0.0258$&$0.0167$'
for U, r in (('1', '0.0435'), ('5', '0.0335'), ('10', '0.0258'), ('43/2', '0.0167')):          # Table 2: both programs must have proved the printed number
    for n in ('one_range', 'two_range'):
        ok = bool(re.search(r'^U = '+re.escape(U)+r': rho_\* >= '+re.escape(r)+r'.*proved', logs[n], re.M)) and row in text
        bad += not ok; print(('ok  ' if ok else 'BAD ')+f'{n}: Table 2, U = {U}: {r}')
for i, (n, k, kind, num, piece) in enumerate(CHECKS):
    x = float(num)*(1.5 if mode == 'control' and i == 4 else 1); v = vals.get((n, k))
    if v is None:
        ok = False
    elif kind == '=':
        d = len(num.split('.')[1]); ok = abs(v-x) <= (.02*abs(x) if mode == 'new' else .5001*10**-d)
    else:
        ok = v <= x+1e-12 if kind == '<' else v >= x-1e-12
    if squeeze(piece) not in text:
        ok = False; print('not in the paper:', piece)
    bad += not ok; print(('ok  ' if ok else 'BAD ')+f'{n}.{k}: log {v}, paper {kind} {num}')
print('RESULT', 'FAIL' if bad else 'PASS', f'{len(CHECKS)+8} numbers compared'); sys.exit(1 if bad else 0)
