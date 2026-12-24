"""Writes the TikZ code of Figure 1: left the directions of the field f_y in a plane of the ball, right the numbers of large_balls.py.
usage: figure.py LOG_OF_large_balls > figure_code.txt"""
import re, sys
R, el, ho, u = 6.3, (-3, -1), (2, 2), 0.46                 # radius, electron, hole, size of the drawing
out = [r"\begin{tikzpicture}[>=stealth]", rf"\draw[gray!55,line width=.5pt,dashed] (0,0) circle ({R*u:.3f});"]
def G(a): q = a[0]**2 + a[1]**2; return (a[0]/q**1.5, a[1]/q**1.5) if q else (0, 0)
for i in range(-7, 8):
    for j in range(-7, 8):
        if i*i + j*j >= R*R or (i, j) in (el, ho): continue
        a, b = G((i - ho[0], j - ho[1])), G((i - el[0], j - el[1])); f = (a[0] - b[0], a[1] - b[1]); s = (f[0]**2 + f[1]**2)**.5
        l = 0.40*s/(s + 0.03)/s*u; tint = int(25 + 60*s/(s + 0.1))
        out.append(rf"\draw[blue!{tint}!gray,line width=.55pt,-{{Stealth[length=2.2pt,width=2pt]}}] ({i*u-f[0]*l:.3f},{j*u-f[1]*l:.3f})--({i*u+f[0]*l:.3f},{j*u+f[1]*l:.3f});")
for (i, j), c, t in ((el, "blue!65!black", "$-$"), (ho, "red!70!black", "$+$")):
    out.append(rf"\fill[{c}] ({i*u:.3f},{j*u:.3f}) circle (.17); \node[white] at ({i*u:.3f},{j*u:.3f}) {{\scriptsize {t}}};")
text = open(sys.argv[1]).read()
A = [(float(a), float(b)) for a, b in re.findall(r"Model A R\s+([\d.]+) .*alpha\) ([\d.]+)", text)]; B = [(float(a), float(b)) for a, b in re.findall(r"static sum R\s+(\d+)\s+R<u>/\(4 pi\) ([\d.]+)", text)]
K = float(re.search(r"J\+kappa ([\d.]+)", text).group(1)); X = lambda v: 24*v; Y = lambda v: 36*(v - 2.0)
out.append(r"\begin{scope}[shift={(5.0,-2.55)}]"); out.append(rf"\draw[->] (0,0)--(6.7,0) node[below=9pt,xshift=-3.3cm] {{\footnotesize $1/R$}}; \draw[->] (0,0)--(0,5.6);")
for v in (0, .05, .1, .15, .2, .25): out.append(rf"\draw ({X(v):.3f},0)--++(0,-.08) node[below] {{\scriptsize ${v:g}$}};")
for v in (2.0, 2.05, 2.1, 2.15): out.append(rf"\draw (0,{Y(v):.3f})--++(-.08,0) node[left] {{\scriptsize ${v:.2f}$}};")
out.append(rf"\draw[dashed,red!70!black] (0,{Y(K):.3f})--(6.5,{Y(K):.3f}) node[above left,xshift=2pt] {{\scriptsize $\kJ+\kappa=2.1312\ldots$}};")
out += [rf"\fill[blue!65!black] ({X(1/r):.3f},{Y(v):.3f}) circle (.062);" for r, v in A] + [rf"\draw[black,line width=.6pt] ({X(1/r)-.06:.3f},{Y(v)-.06:.3f}) rectangle ++(.12,.12);" for r, v in B]
out.append(r"\fill[blue!65!black] (.45,1.15) circle (.062) node[right=3pt,black] {\scriptsize $R(e_2(R)-c_2)/(4\pi\alpha)$, exact coefficient};")
out.append(r"\draw[line width=.6pt] (.39,.54) rectangle ++(.12,.12) node[right=3pt,yshift=-2pt] {\scriptsize $R\langle u\rangle/(4\pi)$, static lattice sum};"); out += [r"\end{scope}", r"\end{tikzpicture}"]
print("\n".join(out))
