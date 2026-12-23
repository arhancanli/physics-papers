# Numbers of Section 8, program 1: the bounds of Theorem 2.2 and Proposition 2.3 by numerical quadrature and a search over eta and w.
# Floating point, a few seconds, below 100 MB. SI input for the two metal rings; the capacitance is an input, s = 1 an optimistic value.
import math, sys
from scipy.integrate import quad
HB,E,MU,K=1.054571817e-34,1.602176634e-19,4e-7*math.pi,1.380649e-23
def simple(u,th):                      # log of eps/(aS), Theorem 2.2; u = C a S
    rho=1.744*(1-th)**1.5*(1+th)**.5*math.sqrt(u) if th<1 else 0.; return math.log(41)-rho,rho
def zeta(u,th,k,r,b): return .568*math.sqrt((r+th/(2*k))/u)+b    # (z+b)/(aS), r = 2 abar/a, b in units of aS
def sharp(u,th,k,r,b=0.):              # log of eps/(aS), Proposition 2.3, best eta and w on a grid
    ze=zeta(u,th,k,r,b); N=ze+math.pi**2*th**2/4; W=lambda x:x*x-th*math.pi*x-ze; x0=th*math.pi/2+math.sqrt((th*math.pi/2)**2+ze); best=(1e9,)
    if x0>=math.pi: return best
    for i in range(1,60):
        w=(math.pi-x0)*(i/60)**2; I=quad(lambda x:math.sqrt(max(W(x),0)),x0,math.pi-w,epsabs=1e-11,limit=200)[0]; g=W(math.pi-w)
        for j in range(1,60):
            eta=(j/60)**2; F=math.sqrt(2*(1-eta)*u)*I
            if math.log(N/(eta*g))-2*F>math.log(.5): continue
            pre=2*math.sqrt(2)/u*(math.sqrt(2*u*N)*(1+math.sqrt((1-eta)/eta))/w+math.sqrt(N/(eta*g))/w**2)
            best=min(best,(math.log(pre)-F,F,eta,w))
    return best
out=[]
def show(name,u,th,k,r,b,freq,unit):
    z=zeta(u,th,k,r,b); hyp=z<=math.pi**2/8*(1-th**2); l1,rho=simple(u,th); hyp=hyp and rho>=1 and 2*rho-2>=math.log(4*(1+th*th)/(1-th*th)); s=sharp(u,th,k,r,b)
    t=lambda l:(-l-math.log(10)-math.log(freq))/math.log(10)      # log10 of the time 0.1/eps, up to which P <= 0.01
    print(f"{name}: CaS={u:.4g} theta={th:.4f} (z+b)/aS={z:.4f} hypotheses {hyp}; rho={rho:.2f}, log10 t = "+(f"{t(l1):.1f}" if hyp else "none")+(f"; sharper: F={s[1]:.1f} eta={s[2]:.3f} w={s[3]:.3f} log10 t = {t(s[0]):.1f} {unit}" if len(s)>1 else "; sharper: none"))
    out.append((name,u,th,t(l1) if hyp else None,t(s[0]) if len(s)>1 else None))
RQ=HB/4/E**2; print(f"hbar/4e^2 = {RQ:.1f} Ohm")
def metal(name,ell,A,lam,Cph,Lg,k=1):
    Lk=MU*lam**2*ell/A; JS=(HB/2/E)**2/Lk; Z=math.sqrt(Lk/Cph); print(f"{name}: kinetic inductance {Lk*1e12:.1f} pH, impedance {Z:.0f} Ohm, JS/k_B = {JS/K:.0f} K, current of one flux quantum {2*math.pi*HB/2/E/Lg*1e6:.3f} uA")
    for s in (1.,.5): show(f"{name}, s={s}",s/2*(RQ/Z)**2,4*k*Lk/(s*Lg),k,2/s,0.,s/2*JS/HB,"s")
for c in ("2.2","4.7","0.11"): metal("film ring %s fF"%c,3e-3,1e-12,90e-9,float(c)*1e-15,3e-9)
print("uniform mode of a loop of 3 mm in vacuum with 3 nH: C = (2/3) eps0 mu0^2 R^3/l^2 = %.3f fF"%(2/3*8.8541878e-12*MU**2*(3e-3/2/math.pi)**3/(3e-9)**2*1e15))
metal("small ring 1 fF",2e-5,5e-15,200e-9,1e-15,2e-11)
for L,C in ((40,4.),(40,40.),(100,40.)): show(f"bosons d=3 L={L} C={C:g}",C*.09*L,0.,1,2*.289/.09,400/L**3/(.09*L),.09*L,"(hbar/hopping), l=infinity")
lim=[-sharp(u,0.,1,2)[0]/math.sqrt(u) for u in (1e4,1e6,1e8)]; bad=int(not lim[0]<lim[1]<lim[2]<math.pi**2/2**.5)+(lim[2]<6.96)
print("ln(aS/eps)/sqrt(CaS) at CaS=1e4, 1e6, 1e8: %.3f %.3f %.3f; limit pi^2/sqrt 2 = %.4f; simple bound 1.744"%(*lim,math.pi**2/2**.5))
time={n:b for n,_,_,_,b in out}; bad+=time["film ring 2.2 fF, s=1.0"]<0; bad+=time["film ring 4.7 fF, s=0.5"]<0      # one second is reached
bad+=sum(a is not None and (b is None or b<a) for *_,a,b in out)                                                         # the sharper bound is never worse
print("TABLE",";".join(f"{n}|{u:.4g}|{th:.4f}|"+"|".join("none" if v is None else f"{v:.1f}" for v in (a,b)) for n,u,th,a,b in out))
print("RESULT","FAIL %d"%bad if bad else "all tests passed"); sys.exit(1 if bad else 0)
