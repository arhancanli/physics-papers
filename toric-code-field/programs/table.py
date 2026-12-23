# The table of the paper from the logs of both programs, in rational arithmetic (the logarithm: floating point, rounded down).  usage: table.py LOG ...
import sys, re, math
from fractions import Fraction as Q
from math import isqrt
def down(x,k): v=x*10**k; m=v.numerator//v.denominator; return f"{m//10**k}.{m%10**k:0{k}d}"
def up(x,k): v=x*10**k; m=-((-v.numerator)//v.denominator); return f"{m//10**k}.{m%10**k:0{k}d}"
WANT={'3.249':'0.0037','10/3':'0.317','7/2':'0.887','4':'2.348','5':'4.795','7':'9.1','10':'15'}; got={}
for f in sys.argv[1:]:
    for l in open(f):
        m=re.match(r'(P[12]) square25@(\S+) .*?a=(\S+) .*flowcut<= (\S+) BELOW 1',l)
        if m: got[m[1],Q(m[2]),Q(m[3])]=Q(m[4])
bad=0; print('J/h  h/J  a  a/J>=  2a/J>=  flow1  flow2  |  by hand 2a/J>=  |  flow at a=0 (both programs)  decay rate of the splitting >=')
for g,a in WANT.items():
    G,A=Q(g),Q(a); r=[got.get((p,G,s)) for s in (A,Q(0)) for p in ('P1','P2')]
    if None in r or max(r)>=1: print(g,'NOT CONFIRMED',r); bad=1; continue
    x=1/G; root=Q(isqrt(int((4+x*x)*10**40))+1,10**20); hand=24-14*x-10*root                  # 2a/J by hand, root rounded up
    phi=max(r[2:]); rate=math.floor((-math.log(float(phi))/6-1e-9)*1e5)/1e5
    print(g,down(x,4),a,down(A/G,5),down(2*A/G,5),up(r[0],8),up(r[1],8),'|',down(hand,4) if hand>0 else '-','|',up(r[2],8),up(r[3],8),f'{rate:.5f}')
print('ALL ROWS CONFIRMED' if not bad else 'TABLE NOT CONFIRMED')
