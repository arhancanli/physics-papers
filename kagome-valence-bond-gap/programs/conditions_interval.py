# Second program for the four conditions of Lemma 6.1 at tau = 1/2: interval arithmetic (mpmath.iv), another bound for the tails (walks cut into pieces of 26 steps), another table for n(L) (enumeration to 20, 4L beyond).
# usage: conditions_interval.py COUNTS_TWO      (output of count_two.cpp)
import sys
from mpmath import iv, mp
iv.prec=120; W={};P={}
for l in open(sys.argv[1]):
    if l[0] not in "cN": continue
    a,n,v=l.split()[:3]; (W if a=="c" else P)[int(n)]=int(v)
half=iv.mpf(1)/2; beta=lambda L: 2*(iv.mpf(1)/8)**(L//2); hi=lambda x: mp.mpf(x.b)
loops=lambda L: iv.mpf(P[L]) if L<=30 else None
def wmax(n):       # upper bound of the number of n-step walks
    r=iv.mpf(1)
    while n>26: r*=iv.mpf(W[26])*2/3; n-=26
    return r*W[n]
def ser(f,poly=0): # sum N_L beta_L f(L): exact counts to 30, bounds 32..600, rest geometric (ratio measured between 548 and 600 = two pieces of 26 steps)
    t=iv.mpf(0)
    for L in range(6,31,2):
        if P[L]: t+=loops(L)*beta(L)*f(L)
    u={L:wmax(L-2)/2*beta(L)*f(L) for L in range(32,602,2)}
    t+=sum(u.values()); r=max(hi(u[L])/mp.mpf(u[L-52].a) for L in range(550,602,2)); assert r<1,r
    return t+iv.mpf(hi(sum(u[L] for L in range(550,602,2))))*r/(1-r)*(1 if not poly else 2)
S=lambda R: ser(lambda L:R**(L-1))
# (I)
R=iv.mpf('1.01406'); top=iv.mpf(4)/3; k=0
while hi(R)<4/3+1e-12:
    R2=R+max(iv.mpf('0.0002'),(R-iv.mpf('1.01406'))/25); 
    if k==0: R2=R+iv.mpf('0.00001')
    assert hi(S(R2))<mp.mpf((1-1/R).a),(R,S(R2)); R=iv.mpf(R2.b); k+=1
print("(I) ok, intervals",k,"s(4/3) =",mp.nstr(hi(S(top)),6))
Rb=iv.mpf('1.0146'); T={6:24,10:32,12:37,14:42,16:47,18:54,20:60}; n=lambda L: T.get(L,4*L); m=lambda L:n(L)-L
F=lambda z,G: ser(lambda L: z**n(L)*iv.exp(m(L)*G/2))
def Gmax(z):
    g=iv.mpf(0)
    for _ in range(200):
        h=iv.mpf(hi(F(z,g)))
        if abs(hi(h)-hi(g))<mp.mpf('1e-25'): break
        g=h
    g=iv.mpf(hi(g)+mp.mpf('1e-15')); assert hi(F(z,g))<=mp.mpf(g.a); return g
g=Gmax(Rb); d1=ser(lambda L:n(L)*Rb**(n(L)-1)*iv.exp(m(L)*g/2),1); d2=ser(lambda L:iv.mpf(m(L))/2*Rb**n(L)*iv.exp(m(L)*g/2),1); q=Rb*d1/(1-d2)
fd=(hi(Gmax(Rb+iv.mpf('0.0001')))-hi(g))/mp.mpf('0.0001'); print("(II) G",mp.nstr(hi(g),6),"q",mp.nstr(hi(q),6),"(difference quotient %s)"%mp.nstr(fd*hi(Rb),6)); assert hi(q)<1
A=iv.mpf(1)
for _ in range(400):
    B=iv.mpf(hi(Rb+ser(lambda L:Rb**L*A**m(L)))); 
    if abs(hi(B)-hi(A))<mp.mpf('1e-25'): break
    A=B
A=iv.mpf(hi(A)+mp.mpf('1e-15')); assert hi(Rb+ser(lambda L:Rb**L*A**m(L)))<=mp.mpf(A.a); e=ser(lambda L:m(L)*Rb**L*A**(m(L)-1),1); print("(III) A",mp.nstr(hi(A),6),"e",mp.nstr(hi(e),6)); assert hi(e)<1
print("(0)",mp.nstr(hi(2*half/iv.sqrt(2)*top),6)); assert hi(2*half/iv.sqrt(2)*top)<1
print("RESULT second program: all conditions at tau = 1/2 hold: OK")
