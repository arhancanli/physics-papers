"""Program 1: test of the remainder bound of ln Gamma in core2.twophi at extreme arguments, against lgamma series at 3000 bits.
(1) the constants: |R_j| |w|^(5+j)/5^j <= 0.122 (j=0,1,2) on |ph w|<=pi/2+0.11, |w| from 0.5 to 1e12;
(2) twophi on E-balls so wide that the ball for |Im y| exceeds a (the case of the corrected line): exact values at random points
    of the wedge |Im E|<=|E+1|/7 inside the ball must lie in the enclosure;
(2b) the same for the branch kmin=None, which is used in the boxes that contain E=-1;
(3) control: the lower bound of |w|^2 that core2.twophi calls (core2.wlow2) must hold at points of three boxes, and the uncorrected
    formula with (a-|Im y|)^2 instead of max(0,a-|Im y|)^2 must break there. With the argument 'control' only (3) is run."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,time,random,math; sys.path.insert(0,HERE)
import core2; from core2 import *
random.seed(7); t=time.time(); bad=0
def rem(w):
    e=acb_series([w,1],3); return e.lgamma()-((e-one*acb(arb(1)/2))*e.log()-e+one*acb((2*arb.pi()).log()/2)+one/(e*acb(12))-one/(e*e*e*acb(360)))
FULL=sys.argv[1:]!=['control']; ctx.prec=3000; best=[0,0,0]; n=0
for r in () if not FULL else (0.5,0.7,1,1.5,2,3,5,9,20,1e2,1e4,1e8,1e12):
    for i in range(61):
        w=acb(r)*acb(0,arb((math.pi/2+0.11)*i/60)).exp(); q=rem(w); n+=1
        for j in range(3): best[j]=max(best[j],float((abs(acb(q[j]))*arb(r)**(5+j)).mid())/5**j)
print("remainder constants:",n,"arguments, largest |R_j||w|^(5+j)/5^j =",["%.5f"%x for x in best],"allowed 0.122:",max(best)<0.122); bad+=max(best)>=0.122
def exact(E0,eb,Z0,zb,k):
    E=acb_series([E0,eb],3); z=acb_series([Z0,zb],3)/acb(AINV0); g=(z*z-one*acb(k*k)).sqrt(); p=-E; kk=(E*E-one).sqrt(); y=p*z/kk
    th=lambda x:((x*I+one).lgamma()-(one-x*I).lgamma())/acb(0,2)
    q=z*(one+p); return th(g*acb(2))*acb(2)-one*acb(arb.pi())-g*acb(2)*(kk*acb(2)).log()-th(y+g)+th(y-g)+((kk*kk*g*acb(2*k))/(q*q-kk*kk*g*g+kk*kk*acb(k*k))).atan()
tests=fails=ext=refused=0; mx=0; rmax=0
for k,Z in () if not FULL else ((-1,169.72),(-1,170.1),(-1,175.0),(-1,180.9),(1,182.65),(1,183.1),(1,188.9)):
    for d in (1e-4,1e-3,0.01,0.05,0.2,0.8):
        for wid in (0.02,0.2,0.5,0.8):
            for M in (0,2,5):
                he=d*wid/2; dl=d*(1-wid)/8; Eb=acb(arb(-1-d*(1-wid/2),he+dl),arb(0,dl)); km=(arb(1+d*1.2)**2-1).sqrt()*arb("1.1")
                for eb,zb in ((1,0),(0,1),(1,1)):
                    ctx.prec=128; E=core2.J(Eb,eb); Zj=core2.J(acb(Z),zb); z=Zj/acb(AINV0); g=(z*z-one*acb(k*k)).sqrt()
                    try: c=twophi(E,z,g,k,M,arb(1),km,arb(d)*arb("1.2"))
                    except (AssertionError,ZeroDivisionError,ValueError): refused+=1; continue
                    if not all(acb(c[j]).is_finite() for j in range(3)): refused+=1; continue
                    y=-E*z/(E*E-one).sqrt(); im=float(acb(y[0]).imag.abs_upper())/(M+1); rmax=max(rmax,im); ext+=im>1
                    for _ in range(4):
                        x=-1-d*(1-wid/2)+random.uniform(-1,1)*(he+dl*0.99); v=random.choice((-1,1,random.uniform(-1,1)))*min(dl,(-1-x)/7)*0.999
                        ctx.prec=3000; ex=exact(acb(x,v),eb,acb(Z),zb,k); ctx.prec=128; tests+=1
                        for j in range(3):
                            a=acb(ex[j]); b=acb(c[j]); ok=bool(b.real.overlaps(a.real) and b.imag.overlaps(a.imag)); fails+=not ok
                            rad=float(b.real.rad())+1e-300; mx=max(mx,float(abs(a.real.mid()-b.real.mid()))/rad)
bad+=fails; print(f"enclosures: {tests} exact points, failures {fails}, largest |error|/radius {mx:.3f}; enclosures with |Im y|-ball larger than a: {ext} (largest ratio {rmax:.1f}); refused by the program itself {refused}")
et=ef=er=0; emx=0
for k,Z in () if not FULL else ((-1,169.71),(-1,169.73),(-1,169.69),(1,182.63),(1,182.66),(1,182.16)):
    for d in (1e-8,1e-5,1e-3,0.02,0.1):
        ctx.prec=128; dm=arb(d)*arb("1.01"); km=arb((arb(-1-d)**2-1).sqrt().abs_upper()); dl=arb((km*km/(2+dm)/8).abs_upper())*arb("0.99"); he=arb(d/2*(1+1e-9)+1e-15)
        Eb=acb(arb(arb(-1-d/2).mid(),he+dl),arb(0,dl))
        for M in (0,2,5):
            for eb,zb in ((1,0),(0,1),(1,1)):
                ctx.prec=128; E=core2.J(Eb,eb); z=core2.J(acb(Z),zb)/acb(AINV0); g=(z*z-one*acb(k*k)).sqrt()
                try: c=twophi(E,z,g,k,M,None,km*arb("1.1"),dm)
                except (AssertionError,ZeroDivisionError,ValueError): er+=1; continue
                if not all(acb(c[j]).is_finite() for j in range(3)): er+=1; continue
                for _ in range(3):
                    s=d*0.999*10**(-random.uniform(0,4)*random.randint(0,1)); v=random.choice((-1,1,random.uniform(-1,1)))*s/8*0.999
                    ctx.prec=3000; ex=exact(acb(arb(-1)-arb(s),arb(v)),eb,acb(Z),zb,k); ctx.prec=128; et+=1
                    for j in range(3):
                        a=acb(ex[j]); b=acb(c[j]); ok=bool(b.real.overlaps(a.real) and b.imag.overlaps(a.imag)); ef+=not ok
                        emx=max(emx,float(abs(a.real.mid()-b.real.mid()))/(float(b.real.rad())+1e-300))
bad+=ef; print(f"branch for boxes that contain E=-1: {et} exact points, failures {ef}, largest |error|/radius {emx:.3f}; refused by the program itself {er}")
if FULL: bad+=(tests<1000)+(ext<200)+(et<300)
# control: the bound of core2 and the uncorrected formula
caught=own=0; tot=0; uncorrected=lambda a,im,v:(a-im)**2+v**2
for k,Z,d in ((-1,169.75,0.003),(-1,170.0,0.018),(1,182.7,0.004)):
    ctx.prec=128; z=arb(Z)/AINV0; g=(z*z-1).sqrt(); a=arb(1); he=0.45*d; dl=d/80; Eb=acb(arb(-1-d*0.55,he),arb(0,dl)); y=-Eb*z/(Eb*Eb-1).sqrt()
    im=y.imag.abs_upper(); v=arb((y.real-g).abs_lower()); im=arb(im); old=uncorrected(a,im,v).sqrt(); new=core2.wlow2(a,im,v).sqrt()
    E=acb(arb(-1-d),arb(0)); yy=-E*z/(E*E-1).sqrt(); true=abs(acb(a,yy.real-g)); tot+=1; caught+=bool(old>true); own+=not new<=true
    print(f"control Z={Z}: |w| at a point of the box {float(true.mid()):.3f}, uncorrected lower bound {float(old.mid()):.3f} (wrong: {bool(old>true)}), bound of core2 {float(new.mid()):.3f} (holds: {bool(new<=true)})")
bad+=own+(caught!=tot)
print(f"RESULT failures {bad}; wrong old bound caught in {caught} of {tot} control boxes; bound of core2 broken in {own}; {time.time()-t:.0f} s")
