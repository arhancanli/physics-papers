"""Certificate, program D: levels of one block of five sites (Proposition 10.6 of the paper).  Shares no code with program C.  Needs numpy and python-flint.
usage: python certificate_d.py [t' U]          default 73/200 6/5 (the main example)

Basis: words in ten spin orbitals (first the five up, then the five down orbitals), sectors of given electron number N, integer matrices q*(k+E0).
Method: exact characteristic polynomials over the integers.  Their roots are real, so Descartes' rule of signs, applied to p(r+y), counts the roots y>0 exactly.
Statements (L1), (L2) as in program C, with the grid chosen differently: one rational shift between every pair of clusters of levels."""
import sys, numpy as np
from fractions import Fraction as Fr; from itertools import combinations; from math import lcm; from flint import fmpz_mat, fmpq_poly, fmpq
tp,U=(Fr(sys.argv[1]),Fr(sys.argv[2])) if len(sys.argv)>2 else (Fr(73,200),Fr(6,5)); q=lcm(tp.denominator,4*U.denominator)
hops=[(0,1,1),(0,3,1),(1,3,tp),(0,2,-1),(0,4,-1),(2,4,-tp)]
def matrix(N):
    words=list(combinations(range(10),N)); pos={w:i for i,w in enumerate(words)}; A=[[0]*len(words) for _ in words]
    for w,i in pos.items():
        s=set(w); A[i][i]=int(q*U*(sum(x in s and x+5 in s for x in range(5))-Fr(N,2)+Fr(5,4)))
        for x,y,t in hops:
            for a,b in ((x,y),(y,x),(x+5,y+5),(y+5,x+5)):
                if b in s and a not in s:          # replace the letter b by a and sort: sign = parity of the letters strictly between
                    v=tuple(sorted((s-{b})|{a})); A[pos[v]][i]-=int(q*t)*(-1)**sum(min(a,b)<c<max(a,b) for c in w)
    return A
M=[matrix(N) for N in range(11)]; p=[fmpz_mat(A).charpoly() for A in M]; memo={}
def above(N,r):                                    # number of levels > r
    if (N,r) not in memo:
        z=r*q; c=[x for x in fmpq_poly(p[N])(fmpq_poly([fmpq(z.numerator,z.denominator),1])).coeffs() if x!=0]; memo[N,r]=sum((u>0)!=(v>0) for u,v in zip(c,c[1:]))
    return memo[N,r]
fl=[np.linalg.eigvalsh(np.array(A,float)/q) for A in M]; E0=fl[4][0]; R=lambda z:Fr(round(z*10**10),10**10); ok=True
sym=all(p[N]==p[10-N] for N in range(5)); ok&=sym; print("D: characteristic polynomials for N and 10-N equal:",sym)
a,b=R(E0-3e-9),R(E0+3e-9); n=lambda N:len(M[N]); c=[(n(N)-above(N,a),n(N)-above(N,b)) for N in range(11)]; good=c==[(0,1) if N in (4,6) else (0,0) for N in range(11)]; ok&=good
print("D: E0 in [%.10f,%.10f], one level each for N=4,6 and no other level below the upper end: %s"%(a,b,good))
need={1:Fr(18,5),3:Fr(9,20),5:Fr(79,10**4)} if len(sys.argv)<3 else {N:R(max(0,fl[N][0]-E0-2e-4)) for N in (1,3,5)}
for N,e in need.items(): z=n(N)-above(N,b+e); ok&=z==0; print("D: (L1) N=%d (and %d): levels below E0+%s: %d"%(N,10-N,float(e),z))
for j in (7,8,9,10):
    f=fl[j]; g=fl[j-2]; good=True; shifts=[]                # walk up: r between the highest level(j-2) still needed and the next level(j)
    i=0
    while i<len(f):
        r=R(f[i]-min(1e-3,abs(f[i]-g[i])/2)); m=n(j)-above(j,r)         # m = number of levels(j) below or at r (r is no root: checked through the counts)
        top=i
        while top+1<len(f) and g[top+1]<r: top+=1            # all these levels(j-2) lie below r in floating point
        good&=(m<=i) and (n(j-2)-above(j-2,r)>=top+1); shifts.append(r); i=top+1
    ok&=good; print("D: (L2) j=%d -> %d: %d shifts: %s"%(j,j-2,len(shifts),"CERTIFIED" if good else "FAILS"))
print("RESULT ok" if ok else "RESULT REFUSED"); sys.exit(0 if ok else 1)
