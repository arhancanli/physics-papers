"""Program 1, resonance for EVERY Z in (Zcr, Zmax]: interval proof box by box in Z.
On each Z box: real phase root E_r(Z) (Phi=0), Phi'<0, then Rouche on |E-E_r-delta*|=sig|delta*|, delta*=-iQ/|Phi'|.
Output: c1<=|Im E|/T<=c2, T=exp(-2pi(zeta|E_r|/k_r-g))."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,time,math; sys.path.insert(0,HERE)
from core1 import *
from newton1 import newton
pi=arb.pi()
def up(x): return float(x.abs_upper())*(1+1e-12)
def box(lo,hi): return arb(lo).union(arb(hi))
import core2
from core2 import Phi as PH, J as JJ
ctx.prec=128
def step(Za,Zb,Ea,Eb,k,model,spec,pad,first,M):
    Zm=arb((Za+Zb)/2); hz=arb(((Zb-Za)/2)*(1+1e-9)+1e-12); Z=acb(arb(Zm.mid(),hz)); z=arb(Z.real)/AINV; g=(z*z-k*k).sqrt()
    Elo=Eb-pad; Ehi=Ea+pad; atedge=Ehi>=-1.0
    if atedge:
        if not first: return None
        Ehi=-1.0
    d=-1.0-Elo
    if d>1.4: return None
    dm=arb(d)*arb("1.01"); km=arb((arb(Elo)**2-1).sqrt().abs_upper()); kmi=None if atedge else (arb(Ehi)**2-1).sqrt()*arb("0.9")
    def thin(E,Z0=acb(Zm),Ed=1):
        kk=(E*E-1).sqrt(); return PH(JJ(acb(E),Ed),JJ(Z0),k,model,spec,10,arb(kk.lower()),arb(kk.abs_upper()),dm)
    def full(E,a,b): return PH(JJ(E,a),JJ(Z,b),k,model,spec,M,kmi,km*arb("1.1"),dm)
    ylo=z*abs(arb(Elo))/km; Tm=arb((-2*pi*(ylo-g)).exp().abs_upper())      # largest T of the box (y falls with |E|)
    if not Tm<0.2: return None
    Emid=arb((Elo+Ehi)/2); he=arb((Ehi-Elo)/2*(1+1e-9)+1e-15)
    # complex E box: contains the discs |E-E_r|<=dl
    dl=arb((Tm*arb('0.8')).abs_upper())
    if atedge:
        if not (pi*z/km>3): return None                                   # T/k^2 increasing in k
        if not dl<km*km/(2+dm)/8: return None                              # disc radius <=|E+1|/8 for every E_r of the box
    elif not dl<(-1-arb(Ehi))/8: return None
    Ebx=acb(arb(Emid.mid(),he+dl),arb(0,dl))
    P10=full(Ebx,1,0); P01=full(Ebx,0,1); P11=full(Ebx,1,1)
    K=arb(P10[2].abs_upper()); mix=arb((P11[2]-P10[2]-P01[2]).abs_upper()); PZ=arb(P01[1].abs_upper())
    # signs of Phi at the two ends, mean value form in Z
    lv=thin(arb(Elo))[0].real; hv=None if atedge else thin(arb(Ehi))[0].real
    c=-thin(Emid)[1].real; sp=2*K*he+mix*hz; m1l=arb((c-sp).lower()); m2=arb((c+sp).upper())
    if not m1l>0: return None
    assert not (lv+PZ*hz<0 or (hv is not None and hv-PZ*hz>0)),'no zero'    # certificate: Phi falls and has one sign at both ends
    if not lv-PZ*hz>0: return None
    if not atedge and not hv+PZ*hz<0: return None
    Qm=arb((Tm/(1-Tm)/2).abs_upper())   # Q<=T/(2(1-T))
    if not Qm/m1l*arb("1.2")<dl: return None
    if atedge:
        z0=arb(z.lower()); Qp=2*pi*z/(arb("0.92")*km)**3*(-2*pi*(arb("0.89")*z0/km-g)).exp()*arb("1.05")
    else:
        rt=(Ebx*Ebx-1).sqrt(); y=-Ebx*z/rt; Tc=arb((-2*pi*(y.real-g)).exp().abs_upper())
        if not Tc<0.5: return None
        Qp=2*pi*arb((acb(z)/(rt**3)).abs_upper())*Tc/(1-Tc)
    sig=arb(0)
    for _ in range(8): sig=arb(((K*(1+sig)**2*Qm/m1l**2+Qp*(1+sig)/m1l)*arb("1.01")+arb("1e-60")).abs_upper())
    if not (sig<arb("0.19") and K*(1+sig)**2*Qm/m1l**2+Qp*(1+sig)/m1l<sig): return None
    w=1-(-4*pi*g).exp(); c1=(1-sig)*w/(2*m2); c2=(1+sig)*w/(2*m1l*(1-Tm))
    if m2/m1l>TIGHT: return None
    # from T(E_r) to T(Re E*): |Re E*-E_r|<=sig Q/|Phi'|, |d ln T/dE|=2 pi z/k^3; T/k^3 increases with k while 2 pi z/(k p)>=3
    if atedge:
        if not 2*pi*z/(km*(1+dm))>3: return None
        k3=arb("0.93")*km
    else: k3=((arb(Ehi)+dl)**2-1).sqrt()
    s=2*pi*z/k3**3*sig*Qm/m1l; c1=c1*(-s).exp(); c2=c2*s.exp()
    return float(arb(c1.lower()))*(1-1e-15),float(arb(c2.upper()))*(1+1e-15),float(sig.abs_upper()),Elo,Ehi,float(m1l.lower()),float(m2.upper())
TIGHT=1.2
def dn4(x): return math.floor(x*1e4)/1e4
def up4(x): return math.ceil(x*1e4)/1e4
def run(name,model,spec,k,Zcr_lo,Zcr_hi,Za,Zmax,out):
    """piece [Za,Zmax]; Za=Zcr_lo (certified lower end): in the first boxes the edge lemma replaces the sign at E=-1"""
    t0=time.time(); Z=Za; Ecur=-1.0; h=0.02; C1,C2,S=9e9,0,0; n=0; edge=Za==Zcr_lo; PM=(0.03,0); f=open(out,'w')
    if not edge: h=0.005; Ecur,_=newton(Z,k,model,spec,-1-0.0625*(Z-Zcr_lo)-0.0011*(Z-Zcr_lo)**2)
    while Z<Zmax:
        while True:
            Zb=min(Z+h,Zmax)
            Eb,_=newton(Zb,k,model,spec,min(Ecur-0.06*(Zb-Z),-1-1e-9)) if Zb>Zcr_hi+1e-4 else (-1.0,0)
            r=None
            for pf,M in [PM]+[(pf,M) for M in (0,2,5) for pf in (0.03,0.1)]:
                pad=pf*(Zb-Z)
                try: r=step(Z,Zb,Ecur,Eb,k,model,spec,pad,edge,M)
                except (AssertionError,ValueError,ZeroDivisionError): r=None
                if r: PM=(pf,M); break
            if r: break
            h/=2
            if h<1e-5: print("FAIL at",Z,h,flush=True); return
        if r[4]<-1.0: edge=False
        f.write(f"{Z!r} {Zb!r} {r[3]!r} {r[4]!r} {r[0]!r} {r[1]!r}\n")
        C1=min(C1,r[0]);C2=max(C2,r[1]);S=max(S,r[2]);n+=1
        if n%400==1: print(f"  {name} Z=[{Z:.5f},{Zb:.5f}] E_r in [{r[3]:.5f},{r[4]:.5f}] |Phi'| in [{r[5]:.4f},{r[6]:.4f}] c in [{dn4(r[0]):.4f},{up4(r[1]):.4f}] sig={r[2]:.2e} pad,M={PM}",flush=True)
        Z=Zb;Ecur=Eb;h=min(h*1.5,0.05)
    print(f"RESULT {name}: every Z in [{Za},{Zmax}] beyond the critical charge has exactly one zero in its disc; {dn4(C1):.4f} <= |Im E|/T <= {up4(C2):.4f}; boxes {n}; max sigma {S:.3e}; {time.time()-t0:.0f} s",flush=True)
RUNS={'1sA':("1s ball R=1.2(2.5Z)^1/3",'ball',('A','1.2'),-1,169.70645,169.70648),
 '2pA':("2p ball R=1.2(2.5Z)^1/3",'ball',('A','1.2'),1,182.62683,182.62686),
 '1sF':("1s ball R=9 fm",'ball',('F','9'),-1,169.68358,169.68361),
 '2pF':("2p ball R=9 fm",'ball',('F','9'),1,182.15348,182.15351)}
if __name__=='__main__':
    key,Za,Zb,out=sys.argv[1:5]; R=RUNS[key]; print("START",key,Za,Zb,flush=True); run(*R,R[4] if Za=='edge' else float(Za),float(Zb),out)
