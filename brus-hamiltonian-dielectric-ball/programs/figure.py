"""Writes the TikZ code of Figure 1.   usage: figure.py LOG [LOG ...]   (logs of static_balls.py for eps = 3, 6, 10)"""
import re, sys

SX, SY, Y0 = 52., 9.5, -.64                                       # cm per unit of 1/R1 and of Y; lower edge
col = ['blue!65!black', 'red!70!black', 'green!45!black']
X = lambda a: a*SX
Y = lambda b: (b - Y0)*SY
out = [r'\begin{tikzpicture}[line width=.5pt]']
top = Y(.08); right = X(.205)
out.append(r'\draw (0,0) rectangle (%.3f,%.3f);' % (right, top))
for t in (0, .05, .1, .15, .2):
    out.append(r'\draw (%.3f,0)--++(0,.1); \node[below,font=\small] at (%.3f,0) {$%g$};' % (X(t), X(t), t))
for t in (-.6, -.5, -.4, -.3, -.2, -.1, 0):
    out.append(r'\draw (0,%.3f)--++(.1,0); \node[left,font=\small] at (0,%.3f) {$%g$};' % (Y(t), Y(t), t))
out.append(r'\node[below=14pt] at (%.3f,0) {$1/R_1$}; \node[left=30pt] at (0,%.3f) {$Y$};' % (right/2, top/2))
for f, c in zip(sys.argv[1:], col):
    s = open(f).read()
    eps = float(re.search(r'^eps (\S+)', s, re.M).group(1))
    lim = float(re.search(r'predicted limit .*? = (-?[\d.]+)', s).group(1)); no = float(re.search(r'without image charges .*? = (-?[\d.]+)', s).group(1))
    p = [(1/float(a), float(b)) for a, b in re.findall(r'R1 ([\d.]+) .*? Y (-?[\d.]+)', s)]
    x, y = p[-1]
    out.append(r'\draw[%s,densely dotted] (0,%.3f)--(%.3f,%.3f);' % (c, Y(lim), X(x), Y(y)))
    out += [r'\fill[%s] (%.3f,%.3f) circle (.075);' % (c, X(a), Y(b)) for a, b in p]
    out.append(r'\fill[%s] (-.09,%.3f) rectangle (.09,%.3f);' % (c, Y(lim) - .09, Y(lim) + .09))
    out.append(r'\draw[%s,line width=.9pt] (-.1,%.3f)--(.1,%.3f) (-.1,%.3f)--(.1,%.3f);' % (c, Y(no) - .1, Y(no) + .1, Y(no) + .1, Y(no) - .1))
    a, b = p[0]
    out.append(r'\node[%s,right,font=\small] at (%.3f,%.3f) {$\eps=%g$};' % (c, X(a) + .1, Y(b), eps) if X(a) + 1.4 < right else r'\node[%s,above,font=\small] at (%.3f,%.3f) {$\eps=%g$};' % (c, X(a) - .1, Y(b) + .08, eps))
out.append(r'\end{tikzpicture}')
print('\n'.join(out))
