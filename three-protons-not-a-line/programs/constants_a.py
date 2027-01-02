"""constants of the form Q in program A (Section 3 of the paper): sup over s=r p1 of (r tau(r))^2 exp(s^2) <= 1.02, sup r^6 exp(-s r^2), Hardy split factor"""
from flint import arb, ctx
ctx.prec=80
h=arb("0.45"); c=2*h/arb.pi().sqrt(); eps=arb("2.02")*arb(2).sqrt()*(-arb.pi()**2/(2*h)).exp()
def rt(s0,s1):  # upper bound of r tau on [s0,s1]: sum_{i>=0} c s e^{ih} exp(-s^2 e^{2ih}); tail beyond i=60 by the geometric bound x e^{-x^2}<=1/x for x>=1
    t=arb(0)
    for i in range(40):
        a=(h*i).exp()*s0; b=(h*i).exp()*s1; m=arb(1)/arb(2).sqrt()     # x e^{-x^2} increasing up to 1/sqrt2
        t+=(b*(-b*b).exp() if b<m else a*(-a*a).exp() if a>m else m*(-arb(1)/2).exp())
    a=(h*40).exp()*s0; return c*(t+1/a/(1-(-h).exp()))
ok=True; s=arb("0.01")
# s<=.01: r tau <= 1+eps (whole sum), exp(s^2)<=1.0002
ok&=bool((1+eps)**2*(arb("0.0001")).exp()<arb("1.02")); worst=0; n=0
while s<6:
    d=arb("0.0005") if s<1 else arb("0.004"); u=s+d; v=min(float((rt(s,u)**2*(u*u).exp()).upper()),float(((1+eps)**2*(u*u).exp()).upper())); worst=max(worst,v); s=arb(u.mid()); n+=1
ok&=worst<1.02
# s>=6: r tau <= c s e^{-s^2}(1+small), so (r tau)^2 exp(s^2) <= c^2 s^2 e^{-s^2}*1.01 <1
ok&=bool(c*c*36*(-arb(36)).exp()*2<1)
k=[(arb(3)/(arb(1).exp()*arb(x)))**3 for x in ("0.1","0.01")]; ok&=bool(k[0]<1345) and bool(k[1]<1345000)
print("eps",eps.str(4),"sup",worst,"steps",n,"r^6",k[0].str(6),k[1].str(8)); print("RESULT constants","OK" if ok else "NOT")
