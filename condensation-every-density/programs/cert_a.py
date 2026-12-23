# Program A.  Certifies the inequality L > R of the paper (condition (C)) for every point of a box of parameters.
# Interval arithmetic: interval.py.
# The boxes [f1,f2]x[y1,y2] with their trial numbers (a,vt) are read from boxes_a.json; they were found by a floating-point search (search_a.py),
# which has no part in the proof.  usage: cert_a.py [algebra] [star] [boxes] [controls]
import json, math, os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from interval import *
# ---- volume functions: N_d(w) = |{q in [0,pi]^d : (1/d) sum (1-cos q_j) <= w}|/pi^d , upper bounds
def W1(x): return np.where(x<=0,0.,np.where(x>=2,1.,np.minimum((acos1(I(np.clip(x,0.,2.)))/PI).h,1.)))                 # x: upper bounds of the argument
def outer(x,n,inner):                                                  # (1/pi) int_0^{arccos(1-x)} inner(x-(1-cos q)) dq by left end points (inner is nondecreasing)
    top=I(acos1(I(np.minimum(x,2.))).h); s=np.zeros_like(x)
    for i in range(n):
        q=top*i/n; s=up(s+inner(up(x-omc(q).l)))
    return np.minimum((I(s)*top/n/PI).h,1.)
class Vol:
    def __init__(s,d):
        s.d=d; per,octv=(140,24) if d==3 else (200,24); s.om=2.**(-np.arange(per*octv,-1,-1)/per)
        if d==2: s.N=outer(2*s.om,1500,W1)
        else:
            gx=4*2.**(-np.arange(150*38,-1,-1)/150); gw=outer(gx,400,W1)
            def w2(x): return np.where(x<=0,0.,np.where(x>=4,1.,gw[np.minimum(np.searchsorted(gx,x),len(gx)-1)]))        # value at the next larger grid point
            s.N=outer(up(3*s.om),300,w2)
        s.N=np.minimum.accumulate(s.N[::-1])[::-1]
def Kc(d,x):                                                          # N_d(w)<=K w^(d/2) for w<=x:  |q_j|<=Q, 1-cos q>=(q^2/2)(1-Q^2/12), ball volume/(2 pi)^d
    Q=acos1(d*iv(x)); r2=2*d/(1-Q*Q/12); return r2/(4*PI) if d==2 else r2*r2.sqrt()/(6*PI*PI)
def check(V,S,s,th,b):                                                # lower bound of L-R on one box
    f1,f2,y1,y2,a,vt=b; d=V.d; neg=(y1==-1.); a=a*(1-2.0**-40); g2=cbrt(f2) if d==3 else I(1.); f2p=g2*g2 if d==3 else I(f2)
    ln=LOG[S]; s=iv(s); th=iv(th); iS=1/iv(S); F1=I(f1); F2=I(f2); VT=I(vt); eta=a*f2p
    if not eta.h<=1: return -9.
    yu=I(0. if neg else y2); yl=I(0. if neg else y1); T3=th/(2*d)
    L=a*(2-s*(2-F1))-g2*(1-yl)-(T3 if neg else 0.)                    # L = a(2-s(2-f)) - f^(1-2/d)(1-y)
    A=4-8*F1; c1=4+2*VT+2*yu/VT; c2=2+2*yu-2*VT-2*yu/VT               # mu <= A w + B, Bs >= B/f^(2/d)
    hi2=c2*F2*g2; lo2=c2*F1*(cbrt(f1) if d==3 else 1.); Bs=g2*c1+I(np.maximum(hi2.h,lo2.h))+(1-F1)*th/(d*VT)
    if f1>0:
        yy=yl if not neg else -(T3/cbrt(f1)); e=I((4*F1*F1*(1+yy)-4*iS).l)
        if e.l>0: A=A+e; Bs=Bs-e/f2p                                  # second lower bound of the zz-correlation
    Bs=I(max(float(Bs.h),0.)); gu=(1+yu*F2/(2-F2))/s; gl=(1-(T3 if neg else 0.))/s; T1=th*iv(S)*F2*gu/(2*d*ln)
    c0=I((A*gu).h if A.h>0 else (A*gl).h); GB=I((gu*Bs).h); T1=I(T1.h); one=I((1-F2).l)
    if f1==0.:
        Kf=I(Kc(d,eta.h).h); n=3000; t=np.arange(1,n+1)/n; vs=a*I(t)*I(t); U=(Kf*vs*(vs.sqrt() if d==3 else 1.)).h; K1=Kf
        vs.l[-1]=vs.h[-1]=a
    else:
        lo=np.searchsorted(V.om,float(eta.h)*2e-7); hi=np.searchsorted(V.om,eta.l); om=V.om[lo:hi]; hh=min(np.searchsorted(V.om,eta.h),len(V.om)-1)
        vs=I(om)/f2p; vs=I(np.append(vs.l,a),np.append(vs.h,a)); o=np.append(om,V.om[hh]); N=np.append(V.N[lo:hi],V.N[hh])
        U=up(N/np.where(up(o*d)<=2,f2,f1)); K1=I(Kc(d,up(vs.h[0]*f2p.h)).h)   # N(x)/x^(d/2) is nondecreasing for x<=2/d
    U=np.maximum.accumulate(U)
    x=c0+GB/vs; b=x.pos().sqrt()/2+T1/vs-one; ph=((a-vs).pos()*b.pos()).h; ph[-1]=0.
    du=np.empty(len(U)-1); du[0]=U[1]; du[1:]=up(U[2:]-U[1:-1]); R=0.
    for z in up(ph[:-1]*du): R=up(R+z)
    v1=I(vs.h[0]); r=v1.sqrt(); c0p=c0.pos().sqrt()/2                   # first interval: int_0^{v1} (a) b(v) d(K1 v^(d/2))
    head=c0p*v1*(r if d==3 else 1.)+GB.sqrt()/2*(iv(Fr(3,2))*v1 if d==3 else 2*r)+(3*T1*r if d==3 else 0.)
    if d==2 and th.h>0: return -INF                                   # int dv/v diverges
    return float((L-(I(R)+a*K1*head)*iS).l)
def cover(bx,top,neg):                                                # the boxes must cover [0,top]x[0,1], and [0,top] once more for G below the product value
    pts=sorted({b[0] for b in bx}|{b[1] for b in bx}); assert pts[0]==0. and pts[-1]==top
    for l,r in zip(pts[:-1],pts[1:]):
        c=[b for b in bx if b[0]<=l and b[1]>=r]; y=0.
        if neg: assert any(b[2]==-1. for b in c)
        for u,w in sorted((b[2],b[3]) for b in c if b[2]!=-1.): assert u<=y; y=max(y,w)
        assert y>=1.
    return True
def algebra():                                                        # M/(2 d S^2) as a polynomial, exact; sign control for the field term
    n=0
    for f in (Fr(1,7),Fr(1,3),Fr(1,2),Fr(5,7),Fr(1)):
     for y in (Fr(-1,20),Fr(0),Fr(1,3),Fr(1)):
      for vt in (Fr(1,5),Fr(1,2),Fr(1)):
       for w in (Fr(0),Fr(1,3),Fr(1)):
        for t3 in (Fr(0),Fr(1,9)):                                     # t3 = theta f^(2/3); tau/S^2 = f t3
         for d in (2,3):
            g=f*(2-f)+y*f*f; z=4-8*f; h=2*d*(2*(1-f)+vt*f)+(2*d*y*f*f+f*t3)/(vt*f); M=4*d*g-2*d*(1-w)*z+h*2*(1-f)
            assert M==2*d*((4-8*f)*w+f*(4+2*vt+2*y/vt)+f*f*(2+2*y-2*vt-2*y/vt)+(1-f)*t3/(d*vt)); n+=1
            for S in (Fr(1,2),Fr(1),Fr(3,2),Fr(2)): assert 4*g-4-4/S+8*(1-f)**2-z==-4/S+4*f*f*(1+y)
    m=Fr(3,5); d=3; mf=1-m*m; zz=4*m*m; good=4*d*mf-2*d*zz+4*d*m*2*m; bad=4*d*mf-2*d*zz-4*d*m*2*m   # product state, S=1, |h|=4 d m, q=0
    print('algebra: identity holds at %d rational points; product state, d=3, S=1, m=3/5, q=0: M = %s with the right sign of the field term, %s with the wrong one (M cannot be negative)'%(n,good,bad)); return good>0>bad
def star():                                                           # S=1/2, d=3: |h|>=5.05 implies |m|>=1/4 at T=0.  Largest eigenvalue of one star, seven spins, by the
    h,hp,a=Fr(505,100),Fr(396,100),Fr(11,20); n=128; A=[[Fr(0)]*n for _ in range(n)]   # Collatz-Wielandt bound max (Av)_i/v_i with a positive rational vector v, exact
    for c in range(n):
        sz=[Fr((c>>k)&1)-Fr(1,2) for k in range(7)]; A[c][c]=hp*(a*sz[0]+(1-a)/6*sum(sz[1:]))
        for k in range(1,7):
            if (c&1)!=((c>>k)&1): A[c^1^(1<<k)][c]+=Fr(1,2)
    B=np.array([[float(x) for x in r] for r in A]); v=np.zeros(n); N=np.array([bin(c).count('1') for c in range(n)])
    for k in range(8):
        i=np.nonzero(N==k)[0]; w,u=np.linalg.eigh(B[np.ix_(i,i)]); v[i]=np.abs(u[:,-1])+1e-13
    q=[Fr(int(x*2**40)+1) for x in v]; lam=max(sum(A[i][j]*q[j] for j in range(n) if A[i][j])/q[i] for i in range(n)); low=(Fr(3,2)+h*h/24-lam)/(h-hp)
    print('star: largest eigenvalue <= %.9f, |m| >= %.6f at |h| >= 5.05'%(float(lam)+1e-9,float(low)-1e-6)); return low>=Fr(1,4)
Q=lambda x:Fr(x).limit_denominator(1000)
def boxes(vol,J):
    ok=True
    for j in J:
        V=vol(j['d']); bx=j['boxes']; cover(bx,j['top'],j['theta']>0); r=[check(V,Q(j['S']),Q(j['s']),Q(j['theta']),b) for b in bx]; bad=sum(not x>0 for x in r); ok&=bad==0
        print('d=%d S>=%s s=%s theta=%s f<=%s: %s, %d boxes, area covered, smallest L-R >= %.5f'%(j['d'],Q(j['S']),Q(j['s']),Q(j['theta']),j['top'],'PROVED' if not bad else 'NOT PROVED (%d boxes)'%bad,len(bx),math.floor(min(r)*1e5)/1e5),flush=True)
    return ok
def best(V,S,s,th,f,y):                                               # one point of parameters, many trial numbers: is there any (a,vt) with L>R ?
    m=min(12.,f**(-2/V.d)); return max((check(V,S,s,th,[f,f,y,y,x*m,vt]),x*m,vt) for x in np.linspace(.05,1,39) for vt in np.linspace(.05,1,39))
def controls(vol):
    ok=True; V3=vol(3); V2=vol(2)
    for V,S,s,th,f,y,why in ((V3,Fr(1),Fr(4,5),Fr(0),1.,0.,'constant 1/2 raised to 4/5'),(V2,Fr(1),Fr(1,2),Fr(0),1.,0.,'d=2 with S=1'),(V3,Fr(1,2),Fr(7,20),Fr(0),1.,0.,'d=3, S=1/2, half filling')):
        x=best(V,S,s,th,f,y); print('control, %s: at f=%g, y=%g the best of 1521 trial pairs (a,vt) gives L-R = %.3f'%(why,f,y,x[0])); ok&=x[0]<0
    x=best(V3,Fr(1),Fr(1,2),Fr(0),1.,0.); print('the same search for the true case d=3, S=1, s=1/2 at f=1, y=0: %.3f'%x[0]); ok&=x[0]>0
    # d=1, T=0 and d=2, T>0: the integral R is infinite.  Partial integrals over v>c (f=1, y=0, a=1, vt=1/2, s=1/10), N_1(x)=arccos(1-x)/pi
    for d,th,txt in ((1,0.,'d=1, T=0'),(2,.01,'d=2, theta=0.01'),(3,.2,'d=3, theta=0.2 (converges)')):
        out=[]
        for k in (4,8,12,16):
            v=np.geomspace(10.**-k,1,40001); vm=np.sqrt(v[1:]*v[:-1]); N=2*np.arcsin(np.sqrt(v/2))/np.pi if d==1 else v/(2*np.pi)*2/2 if d==2 else (6*v)**1.5/(6*np.pi**2)    # smallest order only for d=2,3
            b=.5*np.sqrt(np.maximum(10*(-4+7/vm),0))+th*10/(2*d*math.log(3)*vm); out.append(((1-vm)*b*np.diff(N)).sum())
        g=out[3]-out[2]; print('control, %s: part of R from v>10^-k, k=4,8,12,16: %s'%(txt,' '.join('%.4f'%z for z in out))); ok&=(abs(g-(out[2]-out[1]))<2e-2*g and g>1e-3) if d<3 else g<1e-6
    return ok
if __name__=='__main__':
    t0=time.time(); P=sys.argv[1:] or ['algebra','star','boxes','controls']; cache={}
    def vol(d):
        if d not in cache: cache[d]=Vol(d); print('volume table d=%d: N(1/2)<=%.6f, N(1)<=%.6f (exact value 1/2)'%(d,cache[d].N[np.searchsorted(cache[d].om,.5)],cache[d].N[-1]),flush=True)
        return cache[d]
    J=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'boxes_a.json'))); r=[]
    for p in P: r.append({'algebra':algebra,'star':star,'boxes':lambda:boxes(vol,J),'controls':lambda:controls(vol)}[p]())
    print('RESULT cert_a %s %s'%(' '.join(P),'OK' if all(r) else 'FAIL')); print('time %.0f s'%(time.time()-t0),file=sys.stderr); sys.exit(0 if all(r) else 1)
