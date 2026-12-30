"""Fills the marked places of the paper from the stored logs (and draws figure.pdf with figure.py).
    make_tables.py check             coverage of all boxes, printed
    make_tables.py write PAPER.tex   writes the tables between the marks %BEGIN ... and %END ...
New boxes: put NAME.in into inputs/, its output (run_lines.py) into logs/NAME.log, and run this script again."""
import sys, os, glob, math, json
here = FOLDER = os.path.dirname(os.path.abspath(__file__)); floor = lambda x, k: math.floor(x*10**k+1e-9)/10**k; ceil = lambda x, k: math.ceil(x*10**k-1e-9)/10**k

def collect():
    """box -> (nu_1, S_1, runs, nu_0, largest S, gaps) ; only accepted lines whose input is stored count; everything is taken from the 17-digit numbers of the logs"""
    box = {}
    for f in sorted(glob.glob(here+'/inputs/*.in')):
        log = here+'/logs/'+os.path.basename(f)[:-3]+'.log'
        if not os.path.exists(log): continue
        inp = {l.split()[1]: l.split() for l in open(f) if l.startswith(('RUN', 'SMALL'))}
        for l in open(log):
            t = l.split()
            if not t or t[0] not in ('RUN', 'SMALL') or t[1] not in inp or ' OK' not in l: continue
            i = inp[t[1]]; k = 9 if i[6] == 'XY' else 18; b = box.setdefault(tuple(map(float, i[2:6])), dict(small=[], runs=[])); S = float(t[t.index('tot')+1])+5e-5
            if t[0] == 'RUN':
                nu, r = float(t[3]), float(t[5]); assert nu == float(i[k]) and abs(r-float(i[k+1])) < 1e-12*r; b['runs'].append((nu/r, nu, S, r, i, t))
            else: assert float(t[3]) == float(i[k]); b['small'].append((float(t[3]), S))
    for b in box.values():
        cov, worst = max(b['small']) if b['small'] else (0., 0.); b['nu1'] = cov; b['m1'] = (1-2*worst)**.5; b['gaps'] = []; b['used'] = 0
        for lo, hi, S, r, i, t in sorted(b['runs'], key=lambda z: z[:2]):
            if cov == 0 or lo > cov: b['gaps'].append((cov, lo)); continue
            if hi > cov: cov = hi; worst = max(worst, S); b['used'] += 1
            else: worst = max(worst, S); b['used'] += 1
        b['nu0'] = cov; b['S'] = worst; b['m0'] = (1-2*worst)**.5
    return box

def main_table(box):
    full = [(k, b) for k, b in sorted(box.items(), key=lambda z: (z[0][2], z[0])) if b['used']]; rows = []
    for (a1, a2, u1, u2), b in full:
        u = '$0$' if u2 == 0 else '$%g$ to $%g$' % (u1, u2); rows.append('$%.2f$ to $%.2f$ & %s & $%.4f$ & $%.2f$ & %d \\\\' % (a1, a2, u, floor(b['nu0'], 4), floor(b['m0'], 2), b['used']+1))
    half = (len(rows)+1)//2 if len(rows) > 12 else len(rows); head = '$a=t/J$ & $u=U/J$ & $\\nu_0$ & $m_0$ & checks \\\\'
    col = lambda r: '\\begin{tabular}[t]{@{}llccc@{}}\n\\toprule\n%s\n\\midrule\n%s\n\\bottomrule\n\\end{tabular}' % (head, '\n'.join(r))
    body = col(rows) if half == len(rows) else col(rows[:half])+'\\hfill\n'+col(rows[half:])
    return ('\\begin{table}[ht]\n\\caption{Boxes in which dimer order at zero temperature is proved for \\emph{all} $0<\\nu\\le\\nu_0$, $\\nu=\\hbar\\omega/J$. $m_0$: lower bound of the order in Theorem~\\ref{thm:main}, valid for all these $\\nu$. '
            'The last column is the number of certified computations that cover $(0,\\nu_0]$ without a gap. $\\nu_0$ and $m_0$ are rounded down.}\\label{tab:main}\n\\centering\\small\n%s\n\\end{table}' % body), full

def heavy_table(box):
    cells = {k: b for k, b in box.items() if k[3] > 0 and not b['used'] and b['nu1'] > 0 and abs((k[1]-k[0])-.05) < 1e-9 and abs((k[3]-k[2])-.2) < 1e-9}
    if not cells: return '', cells
    ks = sorted({round(k[0]/.1-.25) for k in cells}); us = sorted({round(k[2]/.2) for k in cells}); rows = []
    val = lambda i, j: min((cells[c]['nu1'] if c in cells else 0) for c in ((round(.1*i, 2), round(.1*i+.05, 2), round(.2*j, 1), round(.2*j+.2, 1)), (round(.1*i+.05, 2), round(.1*i+.1, 2), round(.2*j, 1), round(.2*j+.2, 1))))
    ks = [i for i in ks if any(val(i, j) > 0 for j in us)]
    for j in us:
        v = [val(i, j) for i in ks]
        if max(v) > 0: rows.append('$%.1f$ to $%.1f$ & ' % (.2*j, .2*j+.2)+' & '.join('$%.1f$' % floor(1e3*x, 1) if x > 0 else '--' for x in v)+' \\\\')
    return ('\\begin{table}[ht]\n\\caption{Heavy atoms, with repulsion: certified values of $10^3\\nu_1$. For all $(a,u)$ in the box and \\emph{all} $0<\\nu\\le\\nu_1$ the conclusions of Theorem~\\ref{thm:main} hold with $m_0\\ge%.2f$. Dash: not certified for the whole box. Each entry is the smaller one of the values for two boxes of width $0.05$ in $a$.}\\label{tab:heavy}\n\\centering\\small\n\\begin{tabular}{@{}l%s@{}}\n\\toprule\n$u\\ \\backslash\\ a$ & %s \\\\\n\\midrule\n%s\n\\bottomrule\n\\end{tabular}\n\\end{table}'
            % (floor(min(b['m1'] for b in cells.values()), 2), 'c'*len(ks), ' & '.join('$%.1f$--$%.1f$' % (.1*i, .1*i+.1) for i in ks), '\n'.join(rows))), cells

def run_table(box, key):
    b = box[key]; rows = []
    for lo, hi, S, r, i, t in sorted(b['runs'], key=lambda z: -z[1]):
        k = 9 if i[6] == 'XY' else 18; g = lambda s: float(t[t.index(s)+1])
        rows.append('$%.5f$ & $%.5f$ & $%.0f$ & $%d$ & $%.3f$ & ' % (hi, lo, float(i[k+2]), int(i[k+3]), float(i[k+4]))+' & '.join('$%.3f$' % ceil(g(s), 3) for s in ('Vs', 'Vw', 'H', 'Cs', 'Cw', 'X', 'rho', 'tot'))+' \\\\')
    rows.append('\\multicolumn{13}{@{}l}{all $\\nu\\le%.6f$: Proposition~\\ref{prop:small}, $\\cS\\le%.3f$} \\\\' % (floor(b['nu1'], 6), ceil(max(b['small'])[1], 3)))
    return ('\\begin{table}[ht]\n\\caption{The runs for the box $%.2f\\le a\\le%.2f$, $%.2f\\le u\\le%.2f$. Each line holds for all $\\nu$ between $\\nu_2/r$ and $\\nu_2$; the six numbers and $\\cS$ include the factor \\eqref{grow} and are rounded up.}\\label{tab:runs}\n\\centering\\footnotesize\\setlength{\\tabcolsep}{3.6pt}\n\\begin{tabular}{@{}cccccccccccccc@{}}\n\\toprule\n$\\nu_2$ & $\\nu_2/r$ & $T$ & $m$ & $c$ & $V_s$ & $V_w$ & $h_0$ & $C_s$ & $C_w$ & $X_0$ & $\\varrho$ & $\\cS$ \\\\\n\\midrule\n%s\n\\bottomrule\n\\end{tabular}\n\\end{table}' % (*key, '\n'.join(rows)))

def words(full, box):
    """sentences of the paper that depend on the list of boxes, as TeX commands"""
    U0 = sorted((k, b) for k, b in full if k[3] == 0); parts = []
    for k, b in U0:
        if parts and abs(parts[-1][-1][0][1]-k[0]) < 1e-9: parts[-1].append((k, b))
        else: parts.append([(k, b)])
    rng = ' and '.join('$%g\\le a\\le%g$' % (p[0][0][0], p[-1][0][1]) for p in parts); hi, lo = max(b['nu0'] for k, b in U0), min(b['nu0'] for k, b in U0); rep = [(k, b) for k, b in full if k[3] > 0]; big = max(rep, key=lambda z: z[0][2])
    boxes = 'without repulsion for %s, with $\\nu_0$ falling from $%.3f$ at small $a$ to $%.4f$ at the largest $a$; with repulsion in %s, among them $%g\\le a\\le%g$, $%g\\le u\\le%g$ with $\\nu_0=%.4f$' % (rng, floor(hi, 3), floor(lo, 4), 'one box' if len(rep) == 1 else '%d boxes' % len(rep), *big[0], floor(big[1]['nu0'], 4))
    if len(rep) == 1: boxes = boxes.replace('one box, among them ', 'the box ')
    here = [(k, b) for k, b in U0 if k[0] <= .95 <= k[1]]; small = [(k, b) for k, b in box.items() if k[3] == 0 and k[0] <= .95 <= k[1] and b['nu1'] > 0]
    if here: n0 = here[0][1]['nu0']; ssh = '$a$ and $u$ lie in a box of Table~\\ref{tab:main}, but $\\nu$ is $%.0f$ to $%.0f$ times the $\\nu_0=%.4f$ of this box' % (math.floor(.065/n0), math.ceil(.103/n0), floor(n0, 4))
    else: k, b = U0[-1]; ssh = 'no box contains this $a$; $\\nu$ is $%.1f$ to $%.1f$ times the $\\nu_0=%.4f$ of the nearest box $%g\\le a\\le%g$' % (.065/b['nu0'], .103/b['nu0'], floor(b['nu0'], 4), k[0], k[1])
    if small and not here: ssh += '; for $%g\\le a\\le%g$ order is certified for $\\nu\\le%.4f$ only' % (small[0][0][0], small[0][0][1], floor(small[0][1]['nu1'], 4))
    known = {t[1]: float(t[t.index('tot')+1]) for f in glob.glob(FOLDER+'/logs/u*.log') for t in map(str.split, open(f)) if t and t[0] == 'RUN'}; fl = set()
    for f in glob.glob(FOLDER+'/logs/float_*.log'):          # second program: only lines in which every value is below the certified one count; a line above it is an error
        for t in map(str.split, open(f)):
            if 'grid:' not in t: continue
            i = t.index('grid:'); vals = [float(t[i+2]), float(t[i+4].strip(','))]; quot = [float(t[-3]), float(t[-1])]
            if t[0] in known and abs(float(t[i-2])-known[t[0]]) < 1e-3: assert max(vals) <= known[t[0]] and max(quot) <= 1, t; fl.add(t[0])
    n = sum(b['used'] for k, b in full); s = sum(1 for b in box.values() if b['nu1'] > 0)
    return '\n'.join('\\newcommand{\\%s}{%s}' % z for z in (('BoxList', boxes), ('SSHdistance', ssh), ('NumberRuns', '$%d$' % n), ('NumberSmall', '$%d$' % s), ('NumberBoxes', '$%d$' % len(full)), ('NumberFloat', '$%d$' % len(fl))))

if __name__ == '__main__':
    box = collect(); T1, full = main_table(box); T2, cells = heavy_table(box); gaps = [k for k, b in full if b['gaps']]; n = sum(b['used'] for k, b in full); small = sum(1 for b in box.values() if b['nu1'] > 0)
    print('boxes with a full range: %d, certified runs %d, small-nu checks %d, boxes with a gap above nu_0: %s' % (len(full), n, small, gaps))
    for k, b in full: print('%-26s nu_1 %.6f  nu_0 %.6f  runs %2d  largest S %.4f  m_0 %.4f' % (str(k), b['nu1'], b['nu0'], b['used'], b['S'], b['m0']))
    only = sorted(k for k, b in box.items() if not b['used'] and k not in cells); print('small-nu bound only, outside Table 2:', [(k[0], k[1], k[2], k[3], floor(box[k]['nu1'], 6)) for k in only]); print('boxes of Table 2:', len(cells), 'smallest nu_1 %.6f' % min([b['nu1'] for b in cells.values()] or [0]))
    json.dump([[list(k), b['nu1'], b['nu0'] if b['used'] else 0] for k, b in sorted(box.items())], open(here+'/logs/boxes.json', 'w'))
    if sys.argv[1:2] == ['write']:
        s = open(sys.argv[2]).read(); key = max((k for k, b in full if k[3] > 0), key=lambda k: k[2])
        for mark, text in (('NUMBERS', words(full, box)), ('MAINTABLE', T1), ('HEAVYTABLE', T2), ('RUNTABLE', run_table(box, key))):
            i, j = s.index('%BEGIN '+mark), s.index('%END '+mark); s = s[:i]+'%BEGIN '+mark+'\n'+text+'\n'+s[j:]
        open(sys.argv[2], 'w').write(s)
    print('RESULT', 'PASS' if full and all(b['S'] < .5 for k, b in full) else 'FAIL')
