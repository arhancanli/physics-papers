"""Far proton (Section 7 of the paper), program 2.   usage: far_2.py [H2BOUND]
Localisation of each electron with u (|x-C|<=.9D) and v (|x-C|>=xD), u^2+v^2=1, cost for both (pi/2)^2/((.9-x)D)^2.
Radial lemma: -f''/2-f/r-2f/(D-r) >= (-1/2-2/D-eta) f on 0<r<=.9D with f(.9D)=0, eta=.02.  Proof here by the Riccati inequality: y=f'/f of the comparison solution satisfies y'=c-y^2, c=2(1/2+eta-1/r-g), g=2r/(D(D-r));
a piecewise linear L with L(1)=0, L'<=c-L^2 stays below y, so f has no zero before .9D (on r<=1 f=r exp(-r) is a supersolution because g<=eta)."""
import sys
from flint import arb, ctx, fmpq
ctx.prec=64
Es=arb(fmpq(-13433,10000)); EH2=arb(sys.argv[1] if len(sys.argv)>1 else "-1.1779"); EHp=arb(fmpq(-60264,100000)); eta=fmpq(2,100)
def radial(D1,D2,end=None):
    """all D in [D1,D2] (g decreases in D, the interval grows); end: stop there and return the last lower bound"""
    assert arb(2)/(arb(D1)*(arb(D1)-1))<arb(eta); r=1.0; L=0.0; stop=float(D2)*.9+1e-9 if end is None else end; d1=float(D1); n=0
    while r<stop:
        h=.002 if L>-1 else .0005; s=r+h; g=2*s/(d1*(d1-s)) if d1-s>.05*d1 else 1e9; c=2*(.52-1/r-g)-1e-9          # 1/r at the left end, g at the right end: lower bound of c on the step (doubles, slack 1e-9 covers rounding)
        k=c-L*L-1e-9; N=L+h*k
        for _ in range(3): k=c-max(L*L,N*N)-1e-9; N=L+h*k
        if not c-max(L*L,N*N)-5e-10>=k or N<-40: return False,N
        L=N-1e-12; r=s; n+=1
    return True,L
ok=True; D=fmpq(19); n=0; low=9
while D<50:
    E=D+fmpq(1,4); t,L=radial(D,E); ok&=t; low=min(low,L); n+=1
    if not t: print("radial NOT",D,L); break
    D=E
t,L=radial(fmpq(50),fmpq(50),8.0); big=t and L>=0 and bool(arb(1)/2-arb(1)/8-arb(18)/50>0); print("radial inequality: D in [19,50] in",n,"pieces:",ok,"smallest L %.3f"%low,"; D>=50:",big); ok&=big       # g is smaller for larger D; for r>=8: 1/r<=1/8, g<=18/D
def energies(D,x,UC):
    """lower bounds for both electrons away from C, one near C, both near C; cut between x D and .9 D"""
    c=(arb.pi()/2)**2/((fmpq(9,10)-x)*D)**2; near=-arb(1)/2-2/arb(D)-arb(eta); return EH2-2/arb(x*D)-c+UC,near+EHp-1/arb(x*D)-c+UC,2*near-c+UC
v=energies(fmpq(20),fmpq(55,100),arb(fmpq(3,40))); g=all(bool(x>Es) for x in v); ok&=g; print("(i)  D=20, cut .55 D:",[x.str(6) for x in v],g)          # all three grow with D: coefficients of 1/D: -(2/.55-1.5), -(2+1/.55-1.5), -(4-1.5), of 1/D^2 negative
m=[9.,9.,9.]
for k in range(32):
    D=19+fmpq(k,32); E=D+fmpq(1,32); v=energies(D,fmpq(56,100),1/arb(E)+1/arb(E+11)); g=all(bool(x>Es) for x in v); ok&=g; m=[min(p,float(x.lower())) for p,x in zip(m,v)]
print("(ii) 19<=b<=20, a<=11, cut .56 b: smallest bounds",["%.5f"%x for x in m]); print("RESULT far proton:","OK" if ok else "NOT"); sys.exit(0 if ok else 1)
