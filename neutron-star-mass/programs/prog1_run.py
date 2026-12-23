# Program 1 (main).  Ball arithmetic certificate; every part is one short independent run of one thread.
# usage: prog1_run.py CASE PART [SLOPE]      CASE: bare | 1 | 1.5 | 2  (energy density rho0 in units of 2.7e14 g/cm^3 where the causal core starts)
#   PART: caps | right | left   (together: the largest mass over all central pressures >= p0)
#         radius:M              (largest radius of a star of M solar masses)
#         hand                  (bound for all central pressures <= p0, or <= 0.05 if CASE is 2)
import sys,time; sys.path.insert(0,__file__.rsplit('/',1)[0])
import prog1_lib as L
from prog1_lib import *
def say(*a): print(*a,flush=True)
t0=time.time(); case,part=sys.argv[1:3]; slope=sys.argv[3] if len(sys.argv)>3 else '1'; bare=case=='bare'
c0=arb('2.99792458e10'); Gn=arb('6.67430e-8'); ru=arb('2.7e14'); MS=c0**3/(arb('1.32712440018e26')*(Gn*ru).sqrt()); KM=c0/(Gn*ru).sqrt()/10**5
eos=EOS(None if bare else case,slope=int(slope)); e0=1. if bare else float(case); k=eos.sl+1
h_of_p=lambda p:eos.h0+(k*(arb(p)-eos.p0)/(eos.e0+eos.p0)+1).log()/k          # log-enthalpy in the core
p_of_h=lambda h:eos.p0+(eos.e0+eos.p0)*((k*(h-eos.h0)).exp()-1)/k
Q=dict(N=16,tol=1e-16) if bare else dict(N=12,tol=1e-12)                         # accuracy setting, not part of the proof
say("START prog1",*sys.argv[1:]); 
if not bare: say("rest-mass density at the join",eos.rs[-1].str(12),"p0",eos.p0.str(12),"h0",eos.h0.str(12),"pieces",len(eos.G))
def finish(text,ok): say(text,"OK" if ok else "INCOMPLETE","%.0fs"%(time.time()-t0)); sys.exit(0 if ok else 1)
def mass(a,b=None,**q): return star(eos,arb(a) if b is None else arb(a).union(arb(b)),**{**Q,**q})[0]
def cover(a,b,bound,ref,w,low):
    """cover [a,b] by boxes with M<bound; widths grow by 1.35 and stay below 0.2*(distance to ref); low: a<b<ref"""
    x=a; n=f=0; top=0.
    while x<b:
        w=min(w,.15*(ref-x) if low else .2*(x-ref)); y=min(b,x+w); n+=1
        try: M=mass(x,y); ok=bool(M<bound)
        except (Fail,AssertionError,ValueError): ok=False
        if ok: top=max(top,float(hi(M))); x=y; w*=1.35
        else:
            f+=1; w=(y-x)/2
            if w<1e-12: say("STUCK at",x); return n,f,None
    return n,f,top
def edge(a,b,bound,q): # boxes with a boundary between two pieces of the equation of state at q inside [a,b]
    top=0.; z=1e-9; x=a
    while x<b:
        y=min(b,q*(1+z)); z*=1.25; best=None
        for t in (1e-3,1e-4,1e-5,3e-6):
            try: m=float(hi(crude(eos,arb(x),arb(y),t=t))); best=m if best is None else min(best,m)
            except (Fail,AssertionError,ValueError): pass
            if best is not None and best<float(bound): break
        if best is None or not best<float(bound)*(1-1e-12): return None
        top=max(top,best); x=y
    return top
def below(ref,bound,x0=None):
    """all h from x0 (default: just below p0) up to ref-: list of (n,f,top)"""
    if bare: return cover(float(lo((1+k*arb('0.13')).log()/k)),ref[1],bound,ref[0],1e-2,True)
    cuts=[x for x in eos.hs+[eos.h0] if x0 is None or x>x0]; cuts=cuts[-1:] if x0 is None else cuts; N=F=0; T=0.; x=x0
    for q in cuts:
        a,b=float(lo(q))*(1-1e-8),float(hi(q))*(1+1e-6)
        if x is not None:
            n,f,t=cover(x,a,bound,a*(1+1e-6),1e-3*a,True); N+=n; F+=f
            if t is None: return N,F,None
            T=max(T,t)
        t=edge(a,b,bound,float(hi(q))); N+=1
        if t is None: say("edge box refused"); return N,F,None
        T=max(T,t); x=b
    n,f,t=cover(x,ref[1],bound,ref[0],2e-7*x,True); return N+n,F+f,None if t is None else max(T,t)
if part=='hand': # c = min of eps/p^(3/4) for 0<p<=P, by boxes in the rest-mass density; then M <= mu3/c^2
    rs=[eos.rs[0]*arb('1e-4')]+eos.rs; q=arb('0.75'); kk=20000
    for P in ([arb('0.05')] if case=='2' else [])+[eos.p0]:
        best=None; cnt=0
        for i,G in enumerate(eos.G):
            A=(1+eos.a[i])*eos.K[i]**(-q); B=eos.K[i]**arb('0.25')/(G-1); a,b=rs[i].log(),rs[i+1].log(); top=(P/eos.K[i]).log()/G
            if a>top: break
            for j in range(kk):
                x=(a+(b-a)*j/kk).union(a+(b-a)*(j+1)/kk)
                if x>top: break
                v=lo(A*(x*(1-q*G)).exp()+B*(x*G/4).exp()); best=v if best is None or v<best else best; cnt+=1
            if i==0: v=lo(A*(a*(1-q*G)).exp()); best=min(best,v) # below the grid: the exponent 1-3G/4 is negative, the first term alone is larger
        b=arb('4.55468')/best**2*MS; say("RESULT HAND f=%s boxes %d P=%.6g c>=%s M<=%s Msun OK"%(case,cnt,float(P),best.str(10,radius=False),b.upper().str(9,radius=False)))
    sys.exit()
if part.startswith('radius'):
    Mt=arb(part.split(':')[1])/MS; a,b=float(hi(eos.h0))*1.0001,float(h_of_p(1.6*e0))
    for _ in range(12): c=(a+b)/2; a,b=(c,b) if float(mass(c,N=12,tol=1e-9))<float(Mt) else (a,c)
    h=(a+b)/2
    for _ in range(5): M,dM,_,_=star(eos,arb(h),**Q); h=h-float(M-Mt)/float(dM)
    d=1e-7; br=bool(mass(h-d)<Mt) and bool(mass(h+d)>Mt); x0=None
    hand=1.2105 if part.endswith('1.4') else 1.9553                               # hand bound covers p<=p0, except M=1.4 for CASE 2
    if case=='2' and part.endswith('1.4'): # p from 0.05
        y=float(eos.h0)*.3,float(eos.h0)
        for _ in range(60): c=(y[0]+y[1])/2; pc=sum(1 for q in eos.hs if q<c); y=(c,y[1]) if eos.ser(pc,arb(c),0)[0][0]<arb('0.05') else (y[0],c)
        x0=y[0]*(1-1e-9)
    n,f,top=below((h,h-d),lo(Mt),x0); M,_,r,_=star(eos,arb(h-d).union(arb(h+d)),hcut=arb('1e-6'),**Q); p=p_of_h(arb(h-d).union(arb(h+d)))
    finish("RESULT RADIUS f=%s M=%s boxes %d refused %d bracket %s p_min %s eps_c/2.7e14 %s R [%s,%s] km"%(case,part.split(':')[1],n,f,br,p.str(8),(eos.e0+p-eos.p0).str(8),(r*KM).lower().str(9,radius=False),(r*KM).upper().str(9,radius=False)),br and top is not None)
# ---- largest mass
a,b=float(h_of_p(.8*e0)),float(h_of_p(3*e0))
for _ in range(7): c=(a+b)/2; a,b=(c,b) if float(star(eos,arb(c),N=12,tol=1e-9)[1])>0 else (a,c)
hc=arb((a+b)/2)
for i in range(6): d=star(eos,hc,**Q)[1]; e=star(eos,hc+arb('1e-5'),**Q)[1]; hc=(hc-d*arb('1e-5')/(e-d)).mid()
M,dM,r,st=star(eos,hc,N=20,tol=1e-26); Mlow=lo(M); c=float(hc); d0=5e-6 if bare else 5e-5
if part=='caps':
    say("star at the maximum: h_c",hc.str(18,radius=False),"M",M.str(20),"p_c",p_of_h(hc).str(14),"M/Msun",(M*MS).str(12))
    r=star(eos,hc,hcut=arb('1e-6'),**Q)[2]; Mb,dMb,_,_=star(eos,arb(c-d0).union(arb(c+d0)),N=16,tol=1e-16); up=M+abs(dMb)*arb(d0*1.001)+arb(C.tail) # sup of |dM| times half width, plus the layer below h_cut
    P=5*e0; hP=h_of_p(P); e=eos.e0+eos.sl*(P-eos.p0); q=(P+e/3)/(P+e); um=float(hi(3*(1-q*q)/(8*PI*e)))*(1+1e-15); x,y,g=0.,1e-5,1.1; n=f=0; top=0.
    while x<um:
        n+=1
        try: m=cap(eos,hP,x,y,N=12,tol=1e-10); ok=bool(m<Mlow)
        except (Fail,AssertionError,ValueError): ok=False
        if ok: top=max(top,float(hi(m))); g=1+(g-1)*1.35; x,y=y,min(um,y*g)
        else:
            f+=1; g=1+(g-1)/2; y=x*g if x>0 else y/3
            if g<1+1e-6 or y<1e-12: say("STUCK cap",x); break
    ok=x>=um; U=max(up.upper(),Mlow); W=Mlow.union(U)*MS
    finish("RESULT CENTRE+CAPS f=%s slope=%s caps above p=%g: boxes %d refused %d max %.8g ; M_max [%s,%s] = [%s,%s] Msun R %s km"%(case,slope,P,n,f,top,Mlow.str(18,radius=False),U.str(18,radius=False),W.lower().str(11,radius=False),W.upper().str(11,radius=False),(r*KM).mid().str(8,radius=False)),ok)
if part=='right': n,f,top=cover(c+d0,float(hi(h_of_p(5*e0))),Mlow,c,.1*d0,False)
else: n,f,top=below((c,c-d0),Mlow)
finish("RESULT %s f=%s slope=%s boxes %d refused %d max/Mlow %s"%(part.upper(),case,slope,n,f,None if top is None else '%.12f'%(top/float(Mlow))),top is not None)
