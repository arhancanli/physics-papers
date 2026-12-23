# Turns the logs of the programs of version 2 into the rows, coordinates and sentences of the paper.  check_paper.py compares them with the text.
import math, os, re, sys
LOGS = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs')
def text(name):
    p = os.path.join(LOGS, name+'.log'); return open(p, encoding='utf-8').read() if os.path.exists(p) else ''
def read(name):
    out = {}
    for l in text(name).splitlines():
        if l.split(' ')[0] in ('GROUND', 'JUNCTION', 'SI_GROUND', 'SI_JUNCTION'):
            k, v = l.split(' lower '); v = v.split(); key = re.sub(r' U_J/J \S+ lambda \S+$', '', k) if k.startswith('SI_J') else re.sub(r' lambda \S+$', '', k) if k.startswith('SI_G') else k; out[key] = (float(v[0]), float(v[2])) + tuple(float(x) for x in v[4::2]) + ((k,) if k.startswith('SI') else ())
    return out
A, B = read('bounds_ball'), read('bounds_int')
def pair(k): return min(A[k][0], B[k][0]), max(A[k][1], B[k][1])               # the weaker of the two programs
def low(x, n): return '%.*f' % (n, math.floor(x*10**n+1e-9)/10**n)
def high(x, n): return '%.*f' % (n, math.ceil(x*10**n-1e-9)/10**n)
LAM = (3, 5, 10, 20, 80, 300)
def ground_rows():
    out = []
    for d, us in ((3, ('0.01', '0.1', '1', '4')), (2, ('0.1', '1', '4'))):
        for u in us: out.append('$%d$&$%s$&' % (d, u) + '&'.join('$%s$ / $%s$' % (low(p[0], 3), high(p[1], 2)) for p in (pair('GROUND d %d U/J %s lambda %d' % (d, u, l)) for l in LAM)) + r'\\')
    return out
def junction_rows():
    out = ['$%s$&' % u + '&'.join('$%s$' % low(pair('JUNCTION U_J/J %s lambda %d' % (u, l))[0], 3) for l in LAM) + r'\\' for u in ('0.3', '1', '4', '8', '16')]
    return out + ['upper bound&' + '&'.join('$%s$' % high(pair('JUNCTION U_J/J 1 lambda %d' % l)[1], 2) for l in LAM) + r'\\']
SI = (('SI_JUNCTION a 1e-6 J 1 C_J 1e-15', r'$1\,\mu$m, $1\,$K, $C_J=1\,$fF'), ('SI_JUNCTION a 1e-6 J 5 C_J 1e-15', r'$1\,\mu$m, $5\,$K, $C_J=1\,$fF'), ('SI_JUNCTION a 1e-5 J 24 C_J 1e-15', r'$10\,\mu$m, $24\,$K, $C_J=1\,$fF'),
      ('SI_GROUND a 1e-6 J 1 U/J 1', r'$1\,\mu$m, $1\,$K, $U/J=1$'), ('SI_GROUND a 1e-5 J 24 U/J 0.01', r'$10\,\mu$m, $24\,$K, $U/J=0.01$'))
def si_rows():
    out = []
    for k, name in SI:
        lo, up = pair(k); lam = re.search(r'lambda (\S+)', A[k][-1])[1]; old = '$%s$' % low(min(A[k][2], B[k][2]), 2) if k.startswith('SI_G') else '--'
        out.append('%s&$%s$&$%s$&$%s$&$%s$&%s' % (name, lam, low(lo, 1), high(up, 1), high(up/lo, 1), old) + r'\\')
    return out
def coordinates():
    return [''.join('(%d,%s)' % (l, (low if i == 0 else high)(pair(k % l)[i], 3)) for l in LAM) for k in ('GROUND d 3 U/J 0.1 lambda %d', 'GROUND d 3 U/J 1 lambda %d') for i in (0, 1)]
def tables():
    c = coordinates()
    return r'''\begin{table}[ht]\centering\footnotesize\setlength{\tabcolsep}{4.5pt}
\begin{tabular}{@{}cccccccc@{}}\toprule
$d$&$U/J$&$\lambda=3$&$5$&$10$&$20$&$80$&$300$\\\midrule
''' + '\n'.join(ground_rows()) + r'''
\bottomrule\end{tabular}\medskip
\caption{Capacitance to ground only: the proved bounds $c_*$ and $C(\lambda,c_u)$ for the lower critical field in units of $\frac12g^2J$, as $L\to\infty$. Lower bounds are cut, upper bounds rounded up.}\label{tab:new}
\end{table}

\begin{table}[ht]\centering\footnotesize\setlength{\tabcolsep}{6pt}
\begin{tabular}{@{}ccccccc@{}}\toprule
$U_J/J$&$\lambda=3$&$5$&$10$&$20$&$80$&$300$\\\midrule
''' + '\n'.join(junction_rows()[:-1]) + '\n\\midrule\n' + junction_rows()[-1] + r'''
\bottomrule\end{tabular}\medskip
\caption{Junction capacitance, $d=3$, any $C_0>0$: the proved lower bound $c_J$, and the upper bound $C(\lambda,1)$, which does not depend on $U_J/J$; units and rounding as in Table~\ref{tab:new}.}\label{tab:junction}
\end{table}

\begin{figure}[ht]\centering
\begin{tikzpicture}
\begin{axis}[width=12.6cm,height=6.2cm,xmode=log,xmin=2.7,xmax=340,ymin=0,ymax=7.6,axis lines=left,xlabel={screening length $\lambda$ in lattice units},ylabel={field in units of $g^2J/2$},xtick={3,5,10,20,80,300},xticklabels={$3$,$5$,$10$,$20$,$80$,$300$},ytick={0,1,2,3,4,5,6,7},legend style={at={(0.03,0.98)},anchor=north west,draw=none,fill=none,font=\small},legend cell align=left]
\addplot[thick,red!70!black,mark=*,mark size=1.4pt] coordinates {''' + c[1] + r'''};\addlegendentry{upper bound, $U/J=0.1$}
\addplot[thick,dashed,red!70!black,mark=square*,mark size=1.3pt,mark options={solid}] coordinates {''' + c[3] + r'''};\addlegendentry{upper bound, $U/J=1$}
\addplot[thick,blue!70!black,mark=*,mark size=1.4pt] coordinates {''' + c[0] + r'''};\addlegendentry{lower bound, $U/J=0.1$}
\addplot[thick,dashed,blue!70!black,mark=square*,mark size=1.3pt,mark options={solid}] coordinates {''' + c[2] + r'''};\addlegendentry{lower bound, $U/J=1$}
\end{axis}
\end{tikzpicture}
\caption{The proved bounds of Table~\ref{tab:new} for $d=3$. The lower critical field lies between the blue and the red line of the same kind. The upper bound grows like the logarithm of $\lambda$, the lower one does not.}\label{fig:gap}
\end{figure}'''
def table_real():
    return r'''\begin{table}[ht]\centering\small
\begin{tabular}{@{}lccccc@{}}\toprule
$a$, $J/k_B$, charging&$\lambda$&lower bound&upper bound&ratio&version 1\\\midrule
''' + '\n'.join(si_rows()) + r'''
\bottomrule\end{tabular}\medskip
\caption{Bounds for the lower critical field of the model for $d=3$ and $L\to\infty$, in nanotesla. Theorems~\ref{thm:junction} and \ref{thm:up} in the first three rows, Theorems~\ref{thm:new} and \ref{thm:up} in the last two; the last column is $H_0$ of Theorem~\ref{thm:main}, given with $3.86$ and $18.8$ in version 1. A capacitance of $1\,$fF means $U_J=k_B\cdot7.44\,$K.}\label{tab:real}
\end{table}'''
def programs_text():
    return r'The numbers $c_*$, $c_J$, $C(\lambda,c)$ and $c_u$ of Tables~\ref{tab:new}, \ref{tab:junction} and \ref{tab:real} and of Figure~\ref{fig:gap} come from two programs without common code, one in ball arithmetic and one with intervals of rational numbers. The tables show the weaker of the two results. For each of the two there is a control: slightly better numbers than the proved ones are refused. In a first run this control found a mistake in the choice of $s$ by the first program, which did not affect any number in the tables; it is corrected. Everything else is proved in the text.'
def g(p, s, k=1): return re.search(p, s)[k]
def tests_text():
    s, j = text('four_steps'), text('four_junction'); t = re.search(r'TRIAL direct sum (\S+) (\S+) (\S+) closed form (\S+) (\S+) (\S+)', s)
    return r'\item \emph{The new proofs} (fourth set, floating point). The estimate that follows from \eqref{slow} for the trace in \eqref{shift}: ratio of the two sides at most $%s$ in $%s$ cases; without the second term of \eqref{slow} it fails ($%s$). Lemma~\ref{lem:plaq}: smallest eigenvalue of the difference of the two sides positive for $%s$ random fields; with $1.3\,\mu$ it fails. Condition \eqref{hyp} holds for $%s$ parameter sets with $R(t)$ computed on a fine mesh; with $c$ larger by $0.2$ per cent it fails. The trial field of Section~\ref{sec:up}, summed directly on a torus with $L=240$ for $\lambda=3,10,20$, $c=1$, gives $%s$, $%s$, $%s$ in place of the bounds $%s$, $%s$, $%s$. For the first step of Section~\ref{sec:end}, $60$ other matrices $K$ cost at least $%s$ times as much as the standard one.' % (
        g(r'left/right (\S+)', s), g(r'SWITCHING cases (\d+)', s), g(r'second term (\S+)', s), g(r'PLAQUETTES cases (\d+)', s), g(r'parameter sets (\d+)', s), t[1], t[2], t[3], t[4], t[5], t[6], g(r'standard cost (\S+)', s)) + '\n' + \
        r'\item \emph{Junction capacitance} (fourth set). Inequality \eqref{RP} to second order in $h$, on a ring of $4$ with exact Duhamel functions, holds in $%s$ cases with $C_J\ge0$. With capacitance between next-nearest neighbours only, or with $C_J<0$, it fails (smallest eigenvalues $%s$ and $%s$). So the assumption of the theorem is needed for the proof. The measurement of Section~\ref{sec:junction}, integrated as a differential equation for matrices on a $6\times6$ torus with flux, reproduces $V_t^*PV_t=P-X_t$ and the formula for $\tr PS$, and $N$ is below the diagonal bound; with $0.9$ of the bound this fails. Against exact energies on a ring of $4$ the lower bound is positive in $%s$ of $%s$ cases and reaches at most $%s$ of the energy. So this last test would miss a mistake by a factor of two.' % (
        g(r'REFLECTION cases (\d+)', j), g(r'neighbours (\S+)', j), g(r'coupling (\S+)', j), g(r'positive bound (\d+)', j), g(r'RING cases (\d+)', j), g(r'exact energy (\S+)', j))
