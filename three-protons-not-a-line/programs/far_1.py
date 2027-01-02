"""Far proton (Section 7 of the paper), program 1.  Radial inequality by a piecewise solution of f''=c f in balls, for every D>=19:
T-1/r-2/(D-r) >= -1/2-2/D-1/50 on r<.9D with zero boundary values; f''=c_i f with c_i<=2(1/2+1/50-1/r-g), g=2/(D-r)-2/D=2r/(D(D-r)); f=r exp(-r) for r<=1.
Then the three channels: (i) D>=20, every arrangement; (ii) on a line, 19<=b<=20, a<=11.   usage: far_1.py [H2BOUND]"""
import sys
from flint import arb, ctx, fmpq
ctx.prec=80
Es=arb("-1.3433"); EH2=arb(sys.argv[1] if len(sys.argv)>1 else "-1.1779"); EHp=arb("-0.60264"); eta=arb("0.02")   # bounds for two protons with two electrons and with one electron, from the two papers named in the text
def radial(D1,D2,step=fmpq(1,32)):
    """D in [D1,D2] (D2=None: D>=D1, up to r=8, then by the sign of c)"""
    r=fmpq(1); f=(-arb(1)).exp(); y=f*0; assert 2/(arb(D1)*(arb(D1)-1))<eta; end=fmpq(8) if D2 is None else fmpq(9,10)*D2
    while r<end:
        s=min(r+step,end); g=2/arb(max(D1-s,fmpq(1,10)*D1))-2/arb(D2) if (D2 is not None and s>fmpq(9,10)*D1-fmpq(1,10**6)) else 2*arb(s)/(arb(D1)*(arb(D1)-arb(s)))
        c=arb((2*(arb(fmpq(1,2))+eta-1/arb(r)-g)).lower()); h=arb(s-r)          # 1/r at the left end, g grows with r and falls with D
        if c>0: w=c.sqrt(); C,S=(w*h).cosh(),(w*h).sinh(); f,y=f*C+y*S/w,f*w*S+y*C
        elif c<0: w=(-c).sqrt(); assert w*h<arb(1); C,S=(w*h).cos(),(w*h).sin(); f,y=f*C+y*S/w,-f*w*S+y*C
        else: f,y=f+y*h,y
        if not f>0: return False
        f,y=arb(1),y/f; r=s
    return True if D2 is not None else bool(y>=0) and bool(arb(fmpq(1,2))-arb(fmpq(1,8))-arb(18)/D1>0)      # r>=8: 1/r<=1/8, g<=18/D
ok=True; D=fmpq(19); n=0
while D<50: E=D+fmpq(1,2); t=radial(D,E); ok&=t; n+=1; D=E
t=radial(fmpq(50),None); ok&=t; print("radial inequality: D in [19,50] in",n,"pieces and D>=50:",ok)
cost=lambda D,x:(arb.pi()/2)**2/((arb("0.9")-x)*D)**2; ho=lambda D:-arb(1)/2-2/D-eta
def channels(D,x,UC): c=cost(D,x); return EH2-2/(x*D)-c+UC, ho(D)+EHp-1/(x*D)-c+UC, 2*ho(D)-c+UC
v=channels(arb(20),arb("0.6"),arb("1.5")/20); g=all(bool(x>Es) for x in v); ok&=g; print("(i)  D=20, cut .6 D: both away %s, one away %s, both near %s"%tuple(x.str(6) for x in v),g)          # every line grows with D: the coefficients of 1/D (-1/x*2+1.5, -2-1/x+1.5, -4+1.5) and of 1/D^2 are negative
w=[channels(arb(19)+arb(k)/8,arb("0.55"),1/(arb(19)+arb(k+1)/8)+1/(arb(30)+arb(k+1)/8)) for k in range(8)]; m=[min((q[i] for q in w),key=lambda x:float(x.lower())) for i in range(3)]; g=all(bool(x>Es) for q in w for x in q); ok&=g
print("(ii) 19<=b<=20, a<=11, cut .55 b: both away %s, one away %s, both near %s"%tuple(x.str(6) for x in m),g); print("RESULT far proton:","OK" if ok else "NOT"); sys.exit(0 if ok else 1)
