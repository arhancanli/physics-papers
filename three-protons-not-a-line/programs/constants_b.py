"""bound used by both programs: r^2 tail(r)^2 <= C exp(-p^2 r^2), tail=sum_{k>=0} (2H/sqrt pi) p e^{kH} exp(-p^2 r^2 e^{2kH}), y=p r.  Balls on [.002,7]; y<=.002: r*tail<=1+EPS, factor exp(y^2)<1.00001; y>=7: first term dominates."""
from flint import arb, ctx, fmpq
ctx.prec=60
allok=True
for H,C in ((fmpq(45,100),1.02),(fmpq(42,100),1.02)):
    h=arb(H); mx=arb(0); y=fmpq(1,500); n=0
    while y<7:
        s=y/2048; y=y if y.q<2**60 else fmpq(int(y.p*2**50//y.q),2**50); Y=arb(y)+arb(s)*(arb(1)/2+arb(0,"0.5")); t=arb(0)
        for k in range(0,40):
            e=(k*h).exp(); u=(Y*e)**2; t+=2*h/arb.pi().sqrt()*Y*e*(-u).exp()
        v=(t**2*(Y*Y).exp()).upper(); mx=v if v>mx else mx; y+=s; n+=1
    allok&=bool(mx<C); print("H",float(arb(H).mid()),"steps",n,"largest value",mx.str(8),"below",C,bool(mx<C))
print("RESULT tail bound checked" if allok else "RESULT NOT")
