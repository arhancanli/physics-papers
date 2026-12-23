# Numbers of Theorem 2.2 and Table 1 by interval arithmetic (mpmath iv), V = 1, mu = 3V/2.
from mpmath import iv, mpf
iv.dps=30; K=iv.mpf('10.907143'); Z=iv.mpf(1)/11; I=iv.mpf
up=lambda y:mpf(y.b)
z1=4*iv.exp(-I('4.83'))+iv.exp(-4*I('4.83')); y=I(1)/11; assert z1.b<=(y/(1+y)**12).a; print("tree condition ok")
def E0(x,cw):                       # ground state
    d=I(1)/4-cw-(K-2)*x
    if d.a<=0: return None
    e=24*x*x/d**2; return e if e.b<=1.5 else None
def ET(x,tau,cw,g):                 # Gibbs state
    al=I('4.83')+iv.log(I(g))/6; den=I(1)/4-cw-K*x-al*tau
    if den.a<=0: return None
    f=lambda e: iv.sqrt(24*e)-2*e if e.b<=1.5 else I(3)
    h=lambda P: P*iv.log(Z/P) if P.b<=(Z/iv.e).a else Z/iv.e
    e=(3*x+tau*Z/iv.e)/den; e=I(up(e))
    for _ in range(200):
        n=(x*f(e)+tau*h(e/6))/den; n=I(up(n))
        if n.b>=e.b: break
        e=n
    return e
eps=lambda e: "%.4f"%float(up(I(3)*e/8)) if e is not None else "none"
for t in ('0.005','0.01','0.015','1/55'):
    x=I(1)/55 if '/' in t else I(t); print("RESULT GS t/V=%s eps<=%s"%(t,eps(E0(x,I(0)))))
for t,T in (('0.005','0.02'),('0.01','0.01'),('0.01','0.015'),('0.001','0.04')):
    print("RESULT T>0 t/V=%s T/V=%s eps(spinless)<=%s eps(spin1/2)<=%s"%(t,T,eps(ET(I(t),I(T),I(0),1)),eps(ET(I(t),I(T),I(0),2))))
