# constants, program 1: all numerical conditions of the two theorems, ball arithmetic (Arb through python-flint)
# usage: python3 const1.py        needs python-flint; last line must be RESULT ok
from flint import arb, ctx, fmpz
ctx.prec=200; ok=True
def chk(name,lhs,rhs):
    global ok; r=bool(lhs<rhs); ok&=r; print("%-58s %s < %s  %s"%(name,lhs.str(6,radius=False),rhs.str(6,radius=False),"ok" if r else "FAIL"))
A=lambda s: arb(s)
# ---- classical theorem
def zeta_pl(b): return (-A(1)/2).exp()/(arb.pi()*b.sqrt())
def zeta_sp(b): return (-1-A(3)/(10*b)).exp()/(arb.pi()*b)
def delta(b,z,g=A(1)): return (-b*g/4).exp()/z(b).sqrt()
def notin(d):   # P(t0 not in the infinite good cluster) <= d+d^3+sum_{n>=4}(n-1) 6 7^(n-2) d^n
    y=7*d; s=y*y/(1-y)**2-0  # sum_{n>=2}(n-1) y^n = y^2/(1-y)^2
    s=s-y**2-2*y**3
    return d+d**3+A(6)/49*s
for nm,z,b in(("planar",zeta_pl,14),("vectors",zeta_sp,18)): chk("classical, %s b=%d: 7 delta"%(nm,b),7*delta(A(b),z),A(1))
b=A(20); m=1-4*(1/zeta_pl(b)).log()/(2*b)-2*notin(delta(b,zeta_pl)); chk("classical, planar b=20: 3/5 below chirality",A(3)/5,m)
b=A(30); m=1-8*(1/zeta_sp(b)).log()/(2*b)-2*notin(delta(b,zeta_sp)); chk("classical, vectors b=30: 1/5 below chirality",A(1)/5,m)
# ---- quantum theorem at gamma = 1; the powers of gamma are treated in the text (Lemma 5.1)
S=A("1e20"); b=A("1e20"); a=A("1e-20"); eg=A("1.3e9"); R=fmpz(7*10**12); w=fmpz(6*10**7+1)
def sigma(w): # 2*sum_{odd j<=w}1/j = 2H_{w}-H_{(w-1)/2}
    H=lambda k: (arb(k)+1).digamma()+arb.const_euler()
    return 2*H(w)-H((w-1)//2)
sg=sigma(w); l=arb(R+w+3); n=arb(R)/arb(w); s0=A("19.2"); chk("sigma",sg,s0)
t1=816*s0/n; t2=1728*(1+3/(4*eg))*eg/arb(R); t3=96*s0*(l/arb(w))**2/(n*eg); print("theta1,2,3",t1.str(5),t2.str(5),t3.str(5)); th=t1+t2+t3; chk("theta",th,A("0.63"))
cs=6/S+3*a+(2/a).log()/b; t4=(9*(l+1)**2*cs+17/b)/eg; chk("theta'",t4,A("0.25"))
tau=A(1).exp()-1; Dc=43740*(1+9*tau)*tau**2*l**2/S**2; chk("double commutator / e_g",Dc/eg,A("1e-6")); chk("4 tau/b",4*tau/b,A("1e-6"))
chk("total",th+t4+A("2e-6"),A(1)); chk("collar regular: 4 e_g",4*eg,l/10); chk("Peierls exponent",A("1e11"),l/60-4*tau*eg)
q=6*(-A("1e11")).exp(); u=2*A("0.01")*l**2/(l-1)**2+4*eg/(l-1)**2; e1=(8*A(1).exp()); pr=sum((2*(2*n_+1)**2*e1**n_*6*(-A("1e11")*n_).exp() for n_ in range(1,5)),A(0))*2
chk("order: 0.95 below 1-2u-2P",A("0.95"),1-2*u-2*(pr+2*q)); 
# ---- remark at the end of Section 6: Delta = 0, T = 0, S >= 4e18, other parameters
S=A("4e18"); eg=A("7e8"); R=fmpz(29*10**11); w=fmpz(35*10**6+1); sg=sigma(w); l=arb(R+w+3); n=arb(R)/arb(w)
th=816*sg/n+1728*(1+3/(4*eg))*eg/arb(R)+96*sg*(l/arb(w))**2/(n*eg); t4=9*(l+1)**2*6/S/eg; Dc=43740*(1+9*tau)*tau**2*l**2/S**2/eg
chk("remark: theta",th,A("0.82")); chk("remark: theta'",t4,A("0.17")); chk("remark: total",th+t4+Dc,A("0.99")); chk("remark: 4 e_g",4*eg,l/10); chk("remark: Peierls exponent",A("1e10"),l/60-4*tau*eg)
print("RESULT","ok" if ok else "FAIL")
