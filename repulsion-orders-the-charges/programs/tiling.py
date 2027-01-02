# tiling.py C FILE... : exact check that the boxes of all files cover {U real, w >= C}. Numbers are read as exact fractions of the printed doubles.
import sys
from fractions import Fraction as Q
inf=float('inf'); rd=lambda x:float(x) if 'inf' in x else Q(float(x))
C=Q(sys.argv[1]); R=[tuple(map(rd,l.split()[:4])) for f in sys.argv[2:] for l in open(f) if l.strip() and l[0]!='#']
assert all(a<b and c<d and (a>=0 or b<=0) for a,b,c,d in R)
us=sorted({x for r in R for x in r[:2]}|{-inf,inf}); ws=sorted({x for r in R for x in r[2:]}|{C,inf}); iu={x:i for i,x in enumerate(us)}; iw={x:i for i,x in enumerate(ws)}
cov=[bytearray(len(ws)-1) for _ in range(len(us)-1)]
for a,b,c,d in R:
    for i in range(iu[a],iu[b]):
        for j in range(iw[c],iw[d]): cov[i][j]=1
miss=[(float(us[i]),float(us[i+1]),float(ws[j]),float(ws[j+1])) for i in range(len(us)-1) for j in range(iw[C],len(ws)-1) if not cov[i][j]]
print('boxes',len(R),'elementary rectangles',(len(us)-1)*(len(ws)-1-iw[C]),'not covered',len(miss),miss[:3]); print('RESULT tiling','OK' if not miss else 'FAILED')
