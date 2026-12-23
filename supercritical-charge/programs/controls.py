"""Controls and cross-checks. An input that must fail has to be refused for the stated reason, and this reason is certified as well: the
programs raise 'no zero' only if they have proved that there is no zero in the box. A wrong input that is accepted, or that is refused for
another reason, counts as a failure.   usage: controls.py [section ...]   sections: zcr point edge sea poles box1 box2 mirror"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,re,glob; sys.path.insert(0,HERE); LG=HERE+'/logs/'
from core1 import *
from newton1 import newton
from p1_zcr import zcr,EPS
import core2,p1_res,p2_all,p2_zcr
from mpmath import iv
A=('A','1.2'); F=('F','9'); LEV={'1sA':(A,-1),'2pA':(A,1),'1sF':(F,-1),'2pF':(F,1)}; n=bad=0
def chk(text,ok):
    global n,bad; n+=1; bad+=not ok; print(('ok      ' if ok else 'FAILED  ')+text,flush=True)
def tr(f,*a):
    try: return 'accepted' if f(*a) is not None else 'refused, no reason'
    except (AssertionError,ArithmeticError,ValueError) as e: return str(e)
def s_zcr():
    CENTRE={'1sA':'169.70646057','2pA':'182.62684647','1sF':'169.68359565','2pF':'182.15349379'}
    for key,m in CENTRE.items():
        sp,k=LEV[key]
        for sh in ('0','0.001','-0.001'):
            a=threshold(arb(m)+arb(sh)-EPS,k,'ball',sp)[0]; b=threshold(arb(m)+arb(sh)+EPS,k,'ball',sp)[0]
            c=p2_zcr.D(iv.mpf(m)+iv.mpf(sh)-iv.mpf('0.00001'),k,'ball',sp); d=p2_zcr.D(iv.mpf(m)+iv.mpf(sh)+iv.mpf('0.00001'),k,'ball',sp)
            if sh=='0': ok=bool(a>0 and b<0 and c.a>0 and d.b<0); w='D changes sign'
            elif sh[0]=='-': ok=bool(a>0 and b>0 and c.a>0 and d.a>0); w='D>0 at both ends, so the interval lies below the critical charge'
            else: ok=bool(a<0 and b<0 and c.b<0 and d.b<0); w='D<0 at both ends, so the interval lies above the critical charge'
            chk(f"critical charge {key}, interval {m}+-1e-5 shifted by {sh}: both programs certify {w}",ok)
def s_point():
    t=threshold(arb(150),-1,'ball',('N','0'))[0]; chk(f"point nucleus R=0, Z=150: no finite value of D",not t.is_finite())
    mu=2*((arb(150)/AINV0)**2-1).sqrt(); N=[]
    for e in (5,10,20,40):
        s=0; last=1
        for i in range(60*e):
            K=acb((arb(10).log()*(-arb(i)/60)).exp()).bessel_k(acb(0,mu)).real
            if (K<0 and last>0) or (K>0 and last<0): s+=1; last=-last
        N.append(s)
    w=float(mu*arb(10).log()/arb.pi()); chk(f"reason: the threshold solution K_(i mu)(x), Z=150, has at least {N} certified changes of sign on [1e-5,1], [1e-10,1], [1e-20,1], [1e-40,1], about {w:.3f} for each power of ten",all(abs(a-w*e)<=1 for a,e in zip(N,(5,10,20,40))))
    def first_hi(r):
        x=0.05
        while float(threshold(arb(137.036+x),-1,'ball',('F',r),True)[0].mid())>0: x*=1.05
        return 137.036+x
    Q=[zcr(-1,'ball',('F',r),137.05,first_hi(r)) for r in ("1e-1","1e-4","1e-8","1e-16")]; v=[float(q[0]) for q in Q]
    chk(f"critical charge 1s for radius 1e-1, 1e-4, 1e-8, 1e-16 fm: {v}, falls and stays above 137.036",all(q[1] for q in Q) and v[0]>v[1]>v[2]>v[3]>137.036)
def s_edge():
    ZBA={'1sA':('169.69','169.72'),'2pA':('182.61','182.64'),'1sF':('169.67','169.70'),'2pF':('182.14','182.17')}
    f=lambda Z,k,sp: acb(core2.Phi(core2.J(acb(-1)),core2.J(acb(arb(Z))),k,'ball',sp,0,None,arb("0.000001"),arb("0.001"))[0]).real
    for key,(zb,za) in ZBA.items():
        sp,k=LEV[key]; a=f(za,k,sp); b=f(zb,k,sp); Zl,Zh=p1_res.RUNS[key][4:6]
        chk(f"edge step {key}: Phi(-1,{za}) = {a.str(4)} is negative above the critical charge",bool(a<0))
        chk(f"edge step {key}: Phi(-1,{zb}) = {b.str(4)} is positive below it, so the edge step is refused there",bool(b>0))
        chk(f"edge step {key}: D and Phi have the same sign at both charges",bool(threshold(arb(za),k,'ball',sp)[0]<0) and bool(threshold(arb(zb),k,'ball',sp)[0]>0))
        chk(f"range of program 1, {key}: the start {Zl} lies below and {Zh} above the critical charge",bool(threshold(arb(Zl),k,'ball',sp)[0]>0) and bool(threshold(arb(Zh),k,'ball',sp)[0]<0))
def s_sea():
    LAST=192; BEYOND=300
    for key,(sp,k) in LEV.items():
        try: d=p2_zcr.D(iv.mpf(LAST),k,'ball',sp); ok=bool(d.b<0); w=f"D in [{float(d.a):.4f},{float(d.b):.4f}]"
        except (ArithmeticError,AssertionError) as e: ok=False; w=str(e)
        chk(f"{key}, E=-1, Z={LAST}: all charts finite, {w}: G has no zero, so only the first level of this channel has crossed",ok)
        try: p2_zcr.D(iv.mpf(BEYOND),k,'ball',sp); w='accepted'
        except (ArithmeticError,AssertionError) as e: w=str(e)
        z=zeta(arb(BEYOND)); x0=(8*z*radius(arb(BEYOND),sp)).sqrt(); mu=2*(z*z-1).sqrt(); neg=[i for i in range(40) if acb(x0*arb(1+i/20)).bessel_k(acb(0,mu)).real<0]
        chk(f"{key}, E=-1, Z={BEYOND}: program 2 finds no finite chart ({w}); reason: program 1 certifies G<0 at {len(neg)} points beyond R, so G has a zero",w=='no a priori box' and len(neg)>0)
def s_poles():
    """single poles of p2_pole.py (nominal constants) against the box lists of p1_res.py and p2_all.py; 1e-3: |Re E*-E_r| in program 1 is at most 0.175*0.0034"""
    L={(p,q):[[float(x) for x in l.split()[:6]] for f in sorted(glob.glob(LG+f'p{p}/{q}_*.boxes')) for l in open(f)] for p in (1,2) for q in ('1sA','2pA')}; m=0
    for l in open(LG+'p2_pole.log'):
        t=re.search(r"Z=(\d+) k=([+-]1) ball.*E = (\S+) (\S+) i.*unique_zero=(\w+)",l)
        if not t: continue
        Z=int(t[1]);k=int(t[2]);E=float(t[3]); z=arb(Z)/AINV0; g=(z*z-k*k).sqrt(); y=z*abs(arb(E))/(arb(E)**2-1).sqrt(); T=(-2*arb.pi()*(y-g)).exp(); r=float((-arb(t[4])/T).mid())
        for p in (1,2):
            for b in [b for b in L[p,'1sA' if k==-1 else '2pA'] if b[0]<=Z<=b[1]][:1]:
                m+=1; chk(f"pole Z={Z} k={k}: unique zero, -Im E*/T(Re E*)={r:.4f} in [{b[4]:.4f},{b[5]:.4f}] of program {p}, Re E* in its energy interval",t[5]=='True' and b[4]<=r<=b[5] and b[2]-1e-3<=E<=b[3]+1e-3)
    chk(f"compared: {m} pairs of a pole and a box",m==14)
SHIFT=(0,0.01,-0.01)
def s_box1():
    Z=175.0; h=0.002; e0,_=newton(Z,-1,'ball',A,-1.346); e1,_=newton(Z+h,-1,'ball',A,e0)
    for sh in SHIFT:
        w=tr(p1_res.step,Z,Z+h,e0+sh,e1+sh,-1,'ball',A,0.1*h,False,2); chk(f"program 1, Z in [175,175.002], energy interval shifted by {sh}: {w}",w==('no zero' if sh else 'accepted'))
def s_box2():
    P=p2_all.root(175.001,-1,'ball',A,-1.3464-0.0003j); r=p2_all.box(175.0,175.002,P.real,-1,'ball',A,1.25); h=(r[3]-r[2])/2
    for sh in SHIFT:
        w=tr(p2_all.box,175.0,175.002,P.real+sh,-1,'ball',A,1.25,h); chk(f"program 2, Z in [175,175.002], energy interval of the same half-width {h:.2e} shifted by {sh}: {w}",w==('no zero' if sh else 'accepted'))
def s_mirror():
    P=p2_all.root(180.0,-1,'ball',A,-1.7159-0.00335j); r=p2_all.cbox(180.0,180.0001,P,-1,'ball',A,1.25); Q=P.conjugate()
    for nm,c,want in (('pole',P,'accepted'),('mirror point (it belongs to the other sheet)',Q,'no zero')):
        w=tr(p2_all.cbox,180.0,180.0001,c,-1,'ball',A,1.25,r[8]); chk(f"program 2, Z=180, square of half-width {r[8]:.2e} about the {nm}: {w}",w==want)
print("START"); S={f[2:]:g for f,g in list(globals().items()) if f.startswith('s_')}
for q in sys.argv[1:] or S: S[q]()
print(f"RESULT failures {bad} of {n} checks")
