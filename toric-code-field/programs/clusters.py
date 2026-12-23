# The clusters as lists of points, and input lines for program 1.  usage: python3 clusters.py CASE [CASE ...],  CASE = name:g  with g = J/h
import sys, itertools
from fractions import Fraction
def box(*sides): return list(itertools.product(*[range(a,b+1) for a,b in sides]))
Q=box((-2,2),(-2,2)); C={ # name: (points, z_0, w_0)
 'two':box((-1,0),(0,0)), 'plus5':[p for p in Q if abs(p[0])+abs(p[1])<2], 'square9':box((-1,1),(-1,1)), 'square21':[p for p in Q if abs(p[0])+abs(p[1])<4], 'square25':Q}
def line(name,g):
    P=sorted(C[name]); g=Fraction(g); return f"{name}@{g} 2 {len(P)} "+' '.join(str(c) for p in P for c in p)+f" {g.numerator} {g.denominator} {P.index((0,0))} {P.index((-1,0))}"
if __name__=='__main__':
    for a in sys.argv[1:]: print(line(*a.split(':')))
