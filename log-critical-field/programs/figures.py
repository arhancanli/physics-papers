# Writes the two figures of the paper (TikZ source) from logs/scales.log and the constants.   usage: figures.py LOGFOLDER OUTFOLDER
import sys, re, math, os
logs, out = sys.argv[1:3]; here = os.path.dirname(os.path.abspath(__file__))
ns = {}; exec(open(os.path.join(here, 'scales.py')).read().split('def run')[0], ns)
N = 32; bl = ns['blocks'](N, .5); o = ['\\begin{tikzpicture}[x=0.165cm,y=0.165cm]']
for i, j, b in bl: o.append('\\filldraw[fill=%s,draw=black!55,line width=.25pt] (%g,%g) rectangle ++(%g,%g);' % ({1: 'black!34', 2: 'black!24', 4: 'black!13', 8: 'black!4'}[b], i-16, j-16, b, b))
for R, st, w in ((3, 60, 42), (7, 45, 26), (12.5, 30, 18)):
    for a in range(0, 360, st): o.append('\\draw[->,line width=.6pt,blue!60!black] (%d:%g) arc (%d:%d:%g);' % (a, R, a, a+w, R))
o.append('\\fill[red!75!black] (0,0) circle (.7);\\node[font=\\small] at (0,-18.2) {(a)};\\end{tikzpicture}\\qquad')
L = [l for l in open(os.path.join(logs, 'scales.log')) if l.startswith('a = 0.50') and 'step' in l]
g = [float(re.search(r'2\) = ([\d.]+)', l)[1])*math.pi*math.log(2) for l in L]; k = [float(re.search(r'cost = ([\d.]+)$', l.strip())[1])*.05**.5 for l in L]; Ns = [int(re.search(r'N = +(\d+)', l)[1]) for l in L]
o.append('\\begin{tikzpicture}\\begin{axis}[ybar,bar width=7pt,width=7.4cm,height=6.2cm,ymin=0,ymax=2.9,symbolic x coords={%s},xtick=data,xtick pos=bottom,ytick pos=left,xlabel={$N$ (octave from $N/2$ to $N$)},ylabel={energy per octave, units of $J$},legend columns=2,legend cell align=left,legend image code/.code={\\draw[#1] (0cm,-0.08cm) rectangle (0.22cm,0.14cm);},legend style={font=\\footnotesize,at={(0.5,0.97)},anchor=north,draw=none,/tikz/every even column/.append style={column sep=8pt}},tick label style={font=\\footnotesize},label style={font=\\footnotesize},enlarge x limits=.14]' % ','.join(map(str, Ns)))
o.append('\\addplot[fill=blue!45,draw=blue!60!black] coordinates {%s};\\addlegendentry{gain}' % ' '.join('(%d,%.3f)' % p for p in zip(Ns, g)))
o.append('\\addplot[fill=red!40,draw=red!70!black] coordinates {%s};\\addlegendentry{cost at $U/J=0.1$}' % ' '.join('(%d,%.3f)' % p for p in zip(Ns, k)))
o.append('\\end{axis}\\node[font=\\small] at (2.9,-1.35) {(b)};\\end{tikzpicture}'); open(os.path.join(out, 'fig-scales.tex'), 'w').write('\n'.join(o)+'\n')
f = []
for d, I, xm in ((3, .45535, 9.64), (2, .64289, 4.82)):
    f.append(r'''\begin{tikzpicture}\begin{axis}[width=6.9cm,height=5.6cm,xmin=0,xmax=%g,ymin=0,ymax=1.08,xlabel={$U/J$},title={$d=%d$},title style={font=\small},label style={font=\footnotesize},tick label style={font=\footnotesize},axis on top]
\addplot[draw=none,fill=black!10,domain=0:%g,samples=120] {1/(1+x/%d)} \closedcycle;
\addplot[draw=none,fill=white,domain=0:%g,samples=160] {max(0,1-%g*sqrt(x/2))} \closedcycle;
\addplot[red!70!black,thick,domain=0:%g,samples=60] {1/(1+x/%d)};
\addplot[blue!60!black,thick,domain=0:%g,samples=200] {max(0,1-%g*sqrt(x/2))};
\addplot[black,dashed] coordinates {(0,1) (%g,1)};
\node[font=\footnotesize,red!70!black,anchor=north] at (axis cs:%g,%g) {upper constant};
\node[font=\footnotesize,blue!60!black,anchor=west] at (axis cs:%g,0.13) {lower constant};
\end{axis}\end{tikzpicture}''' % (xm, d, xm, 16*d, xm, I, xm, 16*d, xm, I, xm, .62*xm, 1/(1+.62*xm/16/d)-.03, .03*xm))
open(os.path.join(out, 'fig-constants.tex'), 'w').write('%\n'.join(f)+'\n')
