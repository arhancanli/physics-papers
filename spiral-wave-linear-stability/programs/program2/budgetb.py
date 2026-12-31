"""PROGRAM 2 for the constants of sections 5 and 9 (31 Dec 2026): exact rational arithmetic with outward rounding, only the standard library; imports nothing of the other programs. The slopes of the turned angle of program 1 are typed in as upper bounds (budget.py prints them), those of program 2 follow from its formula.
usage: budgetb.py [bad]     (bad: bound of f_u+5.42 times 1.1: the main inequality must fail)"""
import sys
from fractions import Fraction as Fr
from math import isqrt
B=1<<220
def dn(x): return Fr((x.numerator*B)//x.denominator,B)
def u_(x): return -dn(-x)
class I:                                                    # interval [a,b] of rationals
    def __init__(s,a,b=None): s.a=Fr(a); s.b=Fr(a if b is None else b); assert s.a<=s.b
    def o(x): return x if isinstance(x,I) else I(x)
    def __add__(s,t): t=I.o(t); return I(dn(s.a+t.a),u_(s.b+t.b))
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,t): return s+(-I.o(t))
    def __rsub__(s,t): return I.o(t)-s
    def __mul__(s,t): t=I.o(t); p=[s.a*t.a,s.a*t.b,s.b*t.a,s.b*t.b]; return I(dn(min(p)),u_(max(p)))
    def __truediv__(s,t): t=I.o(t); assert t.a>0 or t.b<0; return s*I(min(1/t.a,1/t.b),max(1/t.a,1/t.b))
    def __rtruediv__(s,t): return I.o(t)/s
    __radd__=__add__; __rmul__=__mul__
    def sqrt(s): assert s.a>=0; f=lambda x: isqrt((x.numerator<<440)//x.denominator); return I(Fr(f(s.a),B),Fr(f(s.b)+1,B))
F=lambda t: I(Fr(t)); hull=lambda x,y: I(max(x.a,y.a),max(x.b,y.b)); bad=len(sys.argv)>1
om=I(Fr("1.3660379081573"),Fr("1.3660379089573")); F1=F("15.34")*(Fr("1.1") if bad else 1); F2=F("10.42"); c0=F("4.68"); eta=Fr("0.8")

def expm(x):                                                # upper bound of e^{-x}: 1/partial sum
    x=Fr(x); t=s=Fr(1)
    for k in range(1,60): t=t*x/k; s+=t
    return I(0,u_(1/s))
def low(j):                                                 # q_j
    return om*j-om/2 if j else I(0)
def gm(j):                                                  # bound of |Gamma_j|: the point where the modulus |(p^2+c0)+i(q-1.6p)| is least, from bisection of the derivative; rigorous through convexity (value minus |slope| times length)
    q=low(j)
    if not j: return I(1/c0.a)
    m=(q.a+q.b)/2; f=lambda p: 4*p*(p*p+c0.a)-Fr(16,5)*(m-Fr(8,5)*p); a,b=Fr(0),Fr(8)
    while b-a>Fr(1,1<<60): c=(a+b)/2; a,b=(c,b) if f(c)<0 else (a,c)
    p=I(dn(a)); w=q-p*Fr(8,5); v=p*p+c0; sl=4*p*v-w*Fr(16,5); sl=max(abs(sl.a),abs(sl.b)); h=(v*v+w*w).a-sl*q.b*Fr(5,8); e=(q.a*Fr(5,8))**2+c0.a; return I(1/I(min(h,e*e)).sqrt().a)
g=[gm(j) for j in range(420)]; k=[I(1/(F("0.81")+low(j)*low(j)).sqrt().a) for j in range(420)]
def grad(j): s=g[j].b; t=1/(2*c0.a); return I(s*(1-c0.a*s)).sqrt() if s<t else I(1/(4*c0.a)).sqrt()
def lapl(j): return 1+2*eta*I(grad(j).b)+F("0.93")*I(g[j].b)
# sup over 1<=r<=2 of .8+.8(r-1)/r-.64(r-1)^2 <=.93: on 1000 pieces, increasing part at the right end, decreasing part at the left end
assert max(Fr(8,10)+Fr(8,10)*Fr(i+1,1001+i)-Fr(64,100)*Fr(i,1000)**2 for i in range(1000))<Fr(93,100)
def cells(j,h,nt,a,a1): d,z,G=I(grad(j).b),lapl(j),I(g[j].b); return I((h*h*(1/I((nt-1)*nt*(nt+1)*(nt+2)).sqrt())*(z+d+G/4+2*j*a*(d+G/2)+(j*a1+j*j*a*a)*G)).b)
def disk(j,N): return I(((I(2).sqrt()*lapl(j)+3*I(grad(j).b))/(N*(N+2))).b)
def joint(P,rows=None):                                               # dual bound with p,q from a search on a coarse grid of rationals
    W=[(x.b*x.b,y.b*y.b) for x,y in P]; X=max(W)[0]; Y=max(w[1] for w in W); px=I(X).sqrt().b; qy=I(Y).sqrt().b; best=None; fw=[(float(a),float(b)) for a,b in W]; f1,f2=float(F1.b),float(F2.b)
    for i in range(36):
        for l in range(48): p,q=float(px)*(.8+i*.0075),float(qy)*1.1*.9**l; v=max(f1*(p+a/p)/2+f2*(q+b/q)/2 for a,b in fw); best=min(best,(v,p,q)) if best else (v,p,q)
    p,q=Fr(best[1]).limit_denominator(10**9),Fr(best[2]).limit_denominator(10**9); l=[(F1*(p+a/p)/2+F2*(q+b/q)/2).b for a,b in W]; d=max(l); return I(d) if rows is None else (I(d),I(max((I(d)*x+64*t*t).b for x,t in zip(l,rows))))
high=lambda M: [(I(g[j].b),I((k[j]*g[j]).b)) for j in range(M+1,420)]
def com(c,th,gap,tau): c=Fr(c)-Fr(1,10000); sl=max(eta,abs(eta-tau)); d=(I(2)/(4*c*(1-th))).sqrt(); y=I(2).sqrt()/c; return I((expm(gap*tau)*(2*(d+sl*y)+(Fr(6)/Fr(9,4)+Fr(1,14))*y)).b)
cA=max((com(3,Fr(7,10),Fr(33,10),Fr(18,10)),com(4,Fr(8,10),Fr(33,10),Fr(18,10))),key=lambda x:x.b); cB=max((com(2,Fr(7,10),2,1),com(2,Fr(8,10),2,1)),key=lambda x:x.b); d40=joint(high(40)); ok=True
k0,be=Fr("0.46423744692")*Fr(3,10),Fr("0.18590475")*Fr(3,10); el={"program 1":(Fr(1,4),10,Fr("0.4735"),Fr("0.3125")),"program 2":(Fr(1,3),12,k0+be/4,k0/Fr(3,2)+be/4)}
fl=lambda x: float(x.b)+5e-7
for name,(h,nt,a,a1) in el.items():
    ce=[cells(j,h,nt,a,a1) for j in range(33)]; J={}
    for n in (0,1): t=[(ce[j]*ce[j]+(lambda x:x*x)(disk(j,min(abs(n-j),n+j)+24))).sqrt() for j in range(33)]; t=[I(x.b) for x in t]; J[n]=joint(high(32)+[(x,k[j]*x) for j,x in enumerate(t)],[I(0)]*len(high(32))+t)[1]      # square of the first component plus the border rows
    worst=joint(high(32)+[(t:=(ce[j]*ce[j]+disk(j,24)*disk(j,24)).sqrt(),k[j]*t) for j in range(33)]); do=joint(high(32)+[(ce[j],k[j]*ce[j]) for j in range(33)])       # N>=24 for every n: one bound for all n<=95
    q=(Fr(1,2)+Fr("0.00045"))**2; o=[]
    for r in (worst*worst+q,do*do+cA*cA+q): s=Fr(round(max(.75,(fl(r)/.6)**.5)*1000),1000); o.append((s,s*Fr(6,10)+r/s,Fr(6,10)+r))
    big=cB*cB+d40*d40+q; m=[Fr(4,10)+J[n]+q for n in (0,1)]; Cs=[I(Fr(4,10)).sqrt()/w/(1-x.sqrt()) for x,w in zip(m,(Fr(3,100),Fr(2,100)))]
    ok&=o[0][1].b<1 and o[1][1].b<1 and big.b<1 and Cs[0].b<192 and Cs[1].b<288 and Cs[0].a>0; print("%s: unresolved cells <=%.5f disk <=%.5f; joint delta all n<=95 %.5f, cells only %.5f; q2<=.5: |E|^2 n<=95 %.5f (s=%.3f; s=1: %.5f), 96..139 %.5f, n>=140 %.5f; Omega_0 %.5f Omega_1 %.5f; Cs<=%.2f, %.2f"%(name,max(map(fl,ce)),fl(disk(0,24)),fl(worst),fl(do),fl(o[0][1]),float(o[0][0]),fl(o[0][2]),fl(o[1][1]),fl(big),fl(m[0]),fl(m[1]),fl(Cs[0]),fl(Cs[1])))
print("|Gamma_33|<=%.6f, |Gamma_41|<=%.6f, delta(|j|>40) %.5f, commutators %.4f, %.4f"%(fl(g[33]),fl(g[41]),fl(d40),fl(cA),fl(cB))); print("RESULT budgetb: %s"%("PASS" if ok else "FAIL"))
