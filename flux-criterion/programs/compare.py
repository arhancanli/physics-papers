"""compares Table 1 and the numbers in the text of the paper with the logs in the folder given as argument"""
import sys, re, os
D = sys.argv[1]; num = r'-?\d+\.?\d*'
curve = {float(l.split()[0]): [float(x) for x in l.split()[1:]] for l in open(D+'/criterion-curve.log') if re.match(r'\s*[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$', l)}
trial = {float(m[1]): float(m[2]) for m in re.finditer(r's=\s*([\d.]+)\s+best trial field ([\d.]+)', open(D+'/criterion-trial.log').read())}
s = (.01, .1, 1, 2, 3, 5, 10, 20, 50, 100)
T = {'H1': (.0032, .032, .289, .529, .732, 1.06, 1.58, 2.10, 2.62, 2.86), 'H2': (.0100, .095, .700, 1.11, 1.40, 1.78, 2.25, 2.62, 2.91, 3.02), 'up': (.0100, .100, 1.000, 1.66, 1.95, 2.29, 2.64, 2.87, 3.03, 3.09)}
bad = 0
for i, x in enumerate(s):
    v = {'H1': curve[x][0], 'H2': curve[x][1], 'up': min(x, 3.14159265, trial.get(x, 9))}
    for k in v:
        d = len(repr(T[k][i]).split('.')[1]); tol = .51*10**-(4 if T[k][i] < .02 else 3 if T[k][i] <= 1 else 2)
        if (abs(v[k]-T[k][i]) > tol if k != 'up' else not -1e-9 <= T[k][i]-v[k] < .01): bad += 1; print('differs', k, x, v[k], T[k][i])
q = [curve[x][1]/curve[x][0] for x in curve]; print('H2/H1 between %.4f and %.4f' % (min(q), max(q))); bad += not (min(q) > 1.005 and max(q) < 3.1416)
e = open(D+'/examples.log').read(); bad += not ('e(0) = -2.00484, e(pi) = -2.38760' in e and '0.3828' in e and '38.68' in e)
t = open(D+'/second.log').read(); bad += 'FAIL' in t or '75 fields' not in t
print('compared: 30 entries of the table, the numbers of Example 7.3;', 'no difference' if not bad else '%d differences' % bad); sys.exit(bad > 0)
