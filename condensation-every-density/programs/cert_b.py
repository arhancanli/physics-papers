# Program B.  Certifies the same inequality L > R in ball arithmetic (python-flint / Arb, 80 bits) with its own boxes, found by its own adaptive search.
# It was written by an AI system that had been asked to check an earlier version of the proof; it had read the whole proof, and it shares no code and no
# boxes with program A.  Volume function: exact integer counts of cells.  usage: cert_b.py [star] [boxes] [large-spin] [controls]
# R = (1/S) int_0^a (a-v) b_+(v) dN~(v), N~(v)=N(f^p v)/f, p=2/d, N(x)=|{omega(q)<=x}|.  Integration by parts: R=(1/S) int N~ (-d phi) for
# phi=(a-v)b_+ nonincreasing (needs st>=0), so only an UPPER bound of N~ is needed.
import numpy as np, math, sys, time
from flint import arb, fmpq, ctx
ctx.prec=80; MIN=fmpq(1,1000)                                     # boxes with a certified margin below 1/1000 are divided further
def up(x): return float(x.upper())+abs(float(x.upper()))*1e-15       # only for printing/searching, never in the proof
class Table:                                                          # N(k/nb) <= cum[k]/n^d , exact integers
    def __init__(s,d,n,nb):
        B=1<<40; c=[]
        for i in range(n):                                            # cell [i,i+1]pi/n, largest cosine at the left end, rounded UP to an integer/2^40
            z=(arb(fmpq(i,n))).cos_pi()*B; c.append(int(z.upper().ceil().unique_fmpz()) if i else B)
        c=np.array(c,dtype=np.int64); D=d*B; h=np.zeros(nb+2,dtype=np.int64)
        if d==2:
            for i in range(n):
                w=D-(c[i]+c[i:]); k=-((-w*nb)//D); k=np.minimum(k,nb+1); b=np.bincount(k,minlength=nb+2); h+=2*b; h[k[0]]-=1
        else:
            I,J=np.triu_indices(n); c2=c[I]+c[J]; wt=np.where(I==J,1,2)
            o=np.argsort(-c2); c2=c2[o]; wt=wt[o]
            for i in range(n):
                w=D-(c[i]+c2); m=np.searchsorted(w,D,side='right'); k=-((-w[:m]*nb)//D); h[:nb+2]+=np.bincount(np.minimum(k,nb+1),weights=wt[:m],minlength=nb+2).astype(np.int64)
        s.cum=np.cumsum(h); s.d=d; s.n=n; s.nb=nb; s.vol=n**d
    def grid(s,x):                                                    # arb x in [0,1] -> fmpq upper bound of N(x)
        k=min(int((x*s.nb).upper().ceil().unique_fmpz()),s.nb); return fmpq(int(min(s.cum[k],s.vol)),s.vol)
def Kc(d,x):  # N(y)<=K y^(d/2) for 0<=y<=x (x<=2/d): |q_j|<=Q=acos(1-dx), 1-cos q>=(q^2/2)(1-Q^2/12), ball volume/(2pi)^d
    Q=(1-d*x).acos(); r2=2*d/(1-Q*Q/12); return r2/(4*arb.pi()) if d==2 else r2*r2.sqrt()/(6*arb.pi()**2)
def coef(d,S,s,th,f1,f2,y1,y2,neg,a,vt,num):        # num: exact -> number type (arb or float); returns upper bounds of the coefficients, lower bound of L
    f1,f2,y1,y2,a,vt=[num(z) for z in (f1,f2,y1,y2,a,vt)]; S=num(S); s=num(s); th=num(th); one=num(1)
    P=lambda x,e: (x**num(fmpq(*e)) if num is not float else x**(e[0]/e[1])) if x>0 else num(0)
    f2p=f2 if d==2 else P(f2,(2,3)); g2=one if d==2 else P(f2,(1,3))
    if neg: L=a*(2-s*(2-f1))-g2-th/(2*d); yu=num(0); gl=(1-th/(2*d))/s
    else:   L=a*(2-s*(2-f1))-g2*(1-y1); yu=y2; gl=(1+y1*f1/(2-f1))/s
    st=g2*(4+2*(1-f1)*(vt+yu/vt)+2*f2*(1+yu))+(1-f1)*th/(d*vt); c0=4-8*f1
    if not neg:
        e=4*f1*f1*(1+y1)-4/S
        if e>0: c0=c0+e; st=st-e/f2p
    gu=(1+yu*f2/(2-f2))/s
    Tt=th*S*f2/((2*S+1).log() if num is not float else math.log(2*S+1))*gu/(2*d)
    return L,gu,gl,c0,st,Tt,f2p,1-f2
def verify(tb,S,s,th,b,J=500):
    f1,f2,y1,y2,neg,a_,vt=b; d=tb.d; L,gu,gl,c0,st,Tt,f2p,w=coef(d,S,s,th,f1,f2,y1,y2,neg,a_,vt,arb); a=arb(a_)
    if not (a*f2p<=1): return None
    if not (st>=0): return None
    F1=arb(f1); F2=arb(f2); c=c0*gu if c0>=0 else c0*gl if c0<0 else (c0*gu).max(c0*gl)
    def phi(v):
        x=c+gu*st/v; x=x.max(arb(0)); z=x.sqrt()/2+Tt/v-w; return (a-v)*z.max(arb(0))
    vs=[a*fmpq(j*j,J*J) for j in range(1,J+1)]; X=[f2p*v for v in vs]; Ns=[]
    for v,x in zip(vs,X):
        c1=[]
        if d*x<fmpq(19,10): c1.append(Kc(d,x)*(v if d==2 else v*v.sqrt()))
        x1=x.min(arb(1))
        if f1>0 or x*d<=2: 
            g=tb.grid(x1); c1.append(arb(g)/(F2 if x*d<=2 else F1)) if (x*d<=2 or f1>0) else None
        if not c1: return None
        Ns.append(c1[0] if len(c1)==1 else c1[0].min(c1[1]))
    ph=[phi(v) for v in vs]; R=arb(0)
    for j in range(J-1): R+=Ns[j+1]*(ph[j]-ph[j+1])
    v1=vs[0]; K1=Kc(d,X[0]); r=v1.sqrt()
    head=c.max(arb(0)).sqrt()/2*(v1 if d==2 else v1*r)+(gu*st).sqrt()/2*(arb(2)*r if d==2 else arb(fmpq(3,2))*v1)+(3*Tt*r if d==3 else 0)
    if d==2 and th>0: return None
    R+=K1*(a*head-(v1 if d==2 else v1*r)*ph[0]); return L-R/arb(S)
class Fl:                                                             # plain floating point search for good (a,vt); no role in the proof
    def __init__(s,tb):
        d=s.d=tb.d; s.x=np.arange(tb.nb+1)/tb.nb; s.N=tb.cum[:tb.nb+1]/tb.vol; Q=np.arccos(np.maximum(1-d*np.minimum(s.x,1.9/d),-1)); r2=2*d/(1-Q**2/12)
        s.K=(r2/(4*np.pi) if d==2 else r2**1.5/(6*np.pi**2)); s.N=np.minimum(s.N,np.where(s.x<1.9/d,s.K*s.x**(d/2),1)); s.K0=s.K[0]
        s.kap=np.where(s.x>0,s.N/np.maximum(s.x,1e-12)**(d/2),s.K0); s.kap[1]=s.K0*1.001
    def val(s,S,sg,th,f1,f2,y1,y2,neg,a,vt,J=220):
        d=s.d; L,gu,gl,c0,st,Tt,f2p,w=coef(d,S,sg,th,f1,f2,y1,y2,neg,a,vt,float)
        if a*f2p>1 or st<0: return -9
        v=a*(np.arange(J+1)/J)**2; vm=(v[1:]+v[:-1])/2; b=.5*np.sqrt(np.maximum((c0*gu if c0>0 else c0*gl)+gu*st/vm,0))+Tt/vm-w
        x=f2p*v; k=np.interp(x,s.x,s.kap); N=k*v**(d/2)*np.where(x*d<=2,1,f2/f1 if f1>0 else 1); return L-(np.maximum(b,0)*(a-vm)*np.diff(N)).sum()/S
    def best(s,S,sg,th,f1,f2,y1,y2,neg):
        am=min(14.,f2**(-2/s.d)*(1-1e-9)); o=math.sqrt(max((0 if neg else y2)+th*max(f1,1e-6)**(-1/3)/(2*s.d),1e-4)); B=(-9,0,0)
        for vt in sorted({round(min(1,max(1/64,o*q))*256)/256 for q in (.5,.7,.85,1,1.2,1.5,2.)}|{1.}):
            for q in np.linspace(.1,1,19):
                a=math.floor(q*am*4096)/4096; x=s.val(S,sg,th,f1,f2,y1,y2,neg,a,vt)
                if x>B[0]: B=(x,a,vt)
        return B
def job(tb,fl,S,s,th,top,save):
    t0=time.time(); fs=[0.,1/1024,1/256,1/64,1/32,1/16,1/8]+[k/16 for k in range(3,17) if k/16<=top]; ys=[0,1/32,1/16,1/8,1/4,1/2,3/4,1.]
    st=[(u,v,p,q,False,0) for u,v in zip(fs[:-1],fs[1:]) for p,q in zip(ys[:-1],ys[1:])]
    if th: st+=[(u,v,0.,0.,True,0) for u,v in zip(fs[:-1],fs[1:])]
    n=0; low=(9,); bad=[]; area=fmpq(0); flag=fmpq(0)
    while st and len(bad)<3:
        f1,f2,y1,y2,neg,k=st.pop(); B=fl.best(float(S),float(s),float(th),f1,f2,y1,y2,neg); r=None
        if B[0]>1.5e-3:
            r=verify(tb,S,s,th,(f1,f2,y1,y2,neg,B[1],B[2]))
            if r is not None and not (r>MIN): r=verify(tb,S,s,th,(f1,f2,y1,y2,neg,B[1],B[2]),4000)
        if r is not None and r>MIN:
            n+=1; lo=math.floor(float(r.lower())*1e5)/1e5; flag+=(fmpq(*f2.as_integer_ratio())-fmpq(*f1.as_integer_ratio())) if neg else 0; low=min(low,(lo,f1,f2,y1,y2,neg,B[1],B[2])); area+=0 if neg else (fmpq(*f2.as_integer_ratio())-fmpq(*f1.as_integer_ratio()))*(fmpq(*y2.as_integer_ratio())-fmpq(*y1.as_integer_ratio()))
            save.append([float(S),tb.d,float(s),float(th),f1,f2,y1,y2,neg,B[1],B[2],lo])
        elif k>=11: bad.append((f1,f2,y1,y2,neg,B))
        elif neg or k%2: m=(f1+f2)/2; st+=[(f1,m,y1,y2,neg,k+1),(m,f2,y1,y2,neg,k+1)]
        else: m=(y1+y2)/2; st+=[(f1,f2,y1,m,neg,k+1),(f1,f2,m,y2,neg,k+1)]
    ok=not bad and not st; assert not ok or (area==fmpq(*top.as_integer_ratio()) and (not th or flag==fmpq(*top.as_integer_ratio())))       # exact area check
    print('d=%d S>=%s s=%s theta=%s f<=%s: '%(tb.d,S,s,th,top)+('PROVED, %d boxes, area covered, smallest L-R >= %.5f'%(n,low[0]) if ok else 'NOT PROVED; box f %.4f..%.4f, y %.4f..%.4f: best L-R found %.4f'%(bad[0][:4]+(bad[0][5][0],))),flush=True); return ok
def star():                                                       # S=1/2, d=3: |h|>=5.05 gives |m|>=1/4 at T=0.  One star: centre spin 1/2, outer spins with total spin J, blocks of size at most 2
    H,hp,a=fmpq(505,100),fmpq(396,100),fmpq(11,20); out=[]
    for J in range(4):
        for M2 in range(-2*J-1,2*J+2,2):
            st=[x for x in ((fmpq(1,2),fmpq(M2-1,2)),(fmpq(-1,2),fmpq(M2+1,2))) if abs(x[1])<=J]; dg=[arb(hp*(a*c+(1-a)/6*o)) for c,o in st]
            if len(st)==1: out.append(dg[0])
            else: u,v=dg; out.append((u+v)/2+(((u-v)/2)**2+arb(J*(J+1)-st[0][1]*st[1][1])/4).sqrt())
    r=[(arb(fmpq(3,2))+H*H/24-z)/arb(H-hp) for z in out]; ok=all(z>=fmpq(1,4) for z in r); print('star: |m| >= %.6f at |h| >= 5.05'%(min(float(z.lower()) for z in r)-1e-6)); return ok
if __name__=='__main__':
    q=fmpq; t0=time.time(); P=sys.argv[1:] or ['star','boxes','large-spin','controls']; r=[]; tb={}
    def T(d):
        if d not in tb: t=Table(3,640,8192) if d==3 else Table(2,16000,32768); tb[d]=(t,Fl(t)); print('volume table d=%d: N(1/2)<=%.6f, N(1)<=%.6f (exact value 1/2)'%(d,t.cum[t.nb//2]/t.vol+1e-6,t.cum[t.nb]/t.vol+1e-6),flush=True)
        return tb[d]
    for p in P:
        if p=='star': r.append(star())
        elif p=='boxes':
            for d,S,s,th,top in ((3,q(1),q(1,2),q(0),1.),(2,q(3,2),q(1,2),q(0),1.),(3,q(1),q(7,20),q(1,5),1.),(3,q(1,2),q(7,20),q(0),.5),(3,q(1,2),q(3,10),q(1,50),.5)): r.append(job(*T(d),S,s,th,top,[]))
        elif p=='large-spin':                                         # not needed for the proof: Lemma on the dependence on S, tested directly
            for d,S,s,th in ((3,q(3,2),q(7,20),q(1,5)),(3,q(5),q(7,20),q(1,5)),(3,q(50),q(7,20),q(1,5)),(2,q(2),q(1,2),q(0))): r.append(job(*T(d),S,s,th,1.,[]))
        elif p=='controls':                                           # single points (f,y): the best trial pair, floating point.  Must be clearly negative, so no division of boxes can help
            for d,S,sg,f,why in ((3,1.,.8,1.,'constant 1/2 raised to 4/5'),(2,1.,.5,1.,'d=2 with S=1'),(3,.5,.35,1.,'d=3, S=1/2, half filling'),(3,1.,.5,1.,'the true case d=3, S=1, s=1/2')):
                F=T(d)[1]; x=min((F.best(S,sg,0.,f,f,y,y,False)[0],y) for y in (0.,.02,.05,.1,.15,.2,.3,.4,.5,.7,1.)); print('control, %s: at f=%s, y=%s the best L-R is %.3f'%(why,f,x[1],x[0])); r.append(x[0]>.05 if why[:3]=='the' else x[0]<-.01)
            x=verify(T(2)[0],q(3,2),q(1,2),q(1,50),(.5,.5,.1,.1,False,1.,.5)); print('control, d=2 with T>0: '+('refused, the integral of dv/v at v=0 diverges' if x is None else 'accepted')); r.append(x is None)
    print('RESULT cert_b %s %s'%(' '.join(P),'OK' if all(r) else 'FAIL')); print('time %.0f s'%(time.time()-t0),file=sys.stderr); sys.exit(0 if all(r) else 1)
