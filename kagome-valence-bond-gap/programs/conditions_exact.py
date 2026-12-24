# The four numerical conditions of Lemma 6.1 at overlap tau, in exact rational arithmetic (upper bounds of convergent sums over self-avoiding loops of the honeycomb lattice).
# usage: conditions_exact.py COUNTS_ONE COUNTS_TWO [tau^2]     counts of count_one.cpp (c_n, N_L) and count_two.cpp (n(L)); tails by c_{m+n} <= (2/3) c_m c_n and 2 N_L <= c_{L-2}
from fractions import Fraction as F
import sys
c={};N={}
for l in open(sys.argv[1]):
    if l[0] not in "cN": continue
    k,n,v=l.split(); (c if k=="c" else N)[int(n)]=int(v)
N={L:v for L,v in N.items() if L<=30}
assert N[6]==3 and N[8]==0 and all(2*N[L]<=c[L-2] for L in N)
t2=F(sys.argv[3]) if len(sys.argv)>3 else F(1,4)          # tau^2
b2=t2/2                                                    # (tau/sqrt2)^2
TAB={int(l.split()[1]):int(l.split()[4]) for l in open(sys.argv[2]) if l[0]=='N'}; TAB={L:v for L,v in TAB.items() if v and L<=26}
nL=lambda L: TAB[L] if L in TAB else 4*L                  # |N*(gamma)| <= nL: enumeration up to 26, 4L beyond
mL=lambda L: nL(L)-L
def total(f,rho2):
    """sum over L of N_L * 2 * b2^(L/2) * f(L); for L >= 32: f(L) <= f(32) * rho2^((L-32)/2) is assumed (checked by the caller for the polynomial factor)"""
    s=sum(N[L]*2*b2**(L//2)*f(L) for L in N)
    x=b2*rho2; ch=lambda j: F(1) if j==0 else F(2,3)*c[j]
    geo=sum(ch(j)*x**(j//2) for j in range(0,30,2)); q=ch(30)*x**15; assert q<1,("tail diverges",float(q))
    return s+c[30]*b2**16*f(32)*geo/(1-q)
up=lambda x,d=10**6: F(-((-x.numerator*d)//x.denominator),d)   # round up
def s(R): return total(lambda L:R**(L-1),R*R)
R0=1/(1-t2); print("tau^2 =",t2,"R0 = %.6f"%R0)
# (0) crude geometric convergence near the boundary: 2 (tau/sqrt2) R0 < 1
assert 4*b2*R0*R0<1; print("(0) 2 tau R0/sqrt2 = %.5f < 1"%(float(4*b2*R0*R0)**.5))
# (I) R_* <= Rlow
Rl=F(1)
for _ in range(60): Rl=up(1/(1-s(Rl)))
Rlow=Rl+F(1,10**5); R=Rlow; steps=0; worst=9
while R<R0:
    R2=min(R0,R+max(F(1,4000),(R-Rlow)/20)); v=s(up(R2)); 
    ok=v<1-1/R
    if not ok:
        R2=R+F(1,40000); v=s(up(R2)); ok=v<1-1/R
    assert ok,("no",float(R),float(v)); worst=min(worst,float(1-1/R-v)); R=R2; steps+=1
print("(I) s(R) < 1-1/R on [%.5f, R0] in %d intervals, s(R0) = %.4f < %.4f: R_* <= %.5f"%(Rlow,steps,s(R0),1-1/R0,Rlow))
Rb=up(Rlow+F(1,2000)); print("    R_b = %.5f"%Rb)
# (II) majorant of the clusters
def expup(x):   # upper bound of e^x for 0<=x<1
    r=F(1);t=F(1)
    for k in range(1,12): t=t*x/k; r+=t
    return up(r+2*t,10**9)
G=F(0)
for _ in range(80):
    E=expup(G/2); G2=up(total(lambda L:Rb**nL(L)*E**mL(L),Rb**8*E**6),10**7)
    if G2==G: break
    G=G2
E=expup(G/2); assert total(lambda L:Rb**nL(L)*E**mL(L),Rb**8*E**6)<=G
grow=F(34,32)**2     # polynomial factor L: (L+2)/L <= 34/32 for L >= 32, squared for safety
A1=total(lambda L:nL(L)*Rb**(nL(L)-1)*E**mL(L),Rb**8*E**6*F(34,32)); A2=total(lambda L:F(mL(L),2)*Rb**nL(L)*E**mL(L),Rb**8*E**6*F(34,32)); assert A2<1
q=Rb*A1/(1-A2); print("(II) G <= %.5f, A1 = %.4f, A2 = %.4f, q = %.4f"%(G,A1,A2,q)); assert q<1
# (III) exploration
A=Rb
for _ in range(200):
    n=up(Rb+total(lambda L:Rb**L*A**mL(L),Rb**2*A**6),10**7)
    if n==A: break
    A=n
assert Rb+total(lambda L:Rb**L*A**mL(L),Rb**2*A**6)<=A
e=total(lambda L:mL(L)*Rb**L*A**(mL(L)-1),Rb**2*A**6*F(34,32)); print("(III) A <= %.5f, e = %.4f"%(A,e)); assert e<1
print("RESULT tau^2 %s all four conditions hold: OK"%t2)
