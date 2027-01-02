# SECOND CERTIFICATE: plain Python, intervals with outward rounding (class I), cells instead of integrals. Units m = 1, g = 1/M. Same plan as certificate.py, other arithmetic.
import math, sys
up=lambda x:math.nextafter(x,math.inf); dn=lambda x:math.nextafter(x,-math.inf)
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=float(a); s.b=float(a if b is None else b); assert s.a<=s.b
    def __add__(s,o): o=J(o); return I(dn(s.a+o.a),up(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-J(o))
    def __rsub__(s,o): return J(o)-s
    def __mul__(s,o):
        o=J(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(dn(min(p)),up(max(p)))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=J(o); assert o.a>0 or o.b<0; p=[s.a/o.a,s.a/o.b,s.b/o.a,s.b/o.b]; return I(dn(min(p)),up(max(p)))
    def __rtruediv__(s,o): return J(o)/s
    def __pow__(s,e): # s>=0, real e>0
        if s.b<=0: return I(0,0)
        e=J(e); r=exp(e*log(I(max(s.a,1e-300),s.b))); return I(0 if s.a<=1e-300 else r.a,r.b)
def J(x): return x if isinstance(x,I) else I(x)
def mono(f): return lambda x:(lambda x:I(dn(dn(f(x.a))),up(up(f(x.b)))))(J(x))
exp=mono(math.exp); log=mono(math.log)
def sqrt(x): x=J(x); return I(max(0,dn(math.sqrt(max(0,x.a)))),up(math.sqrt(x.b)))
def hull(*q): return I(min(J(x).a for x in q),max(J(x).b for x in q))
PI=I(3.141592653589793,3.1415926535897936); X=lambda s:I(dn(float(s)),up(float(s)))
A0=X('1.75'); MST=log(A0+sqrt(1+A0*A0))/A0
def sinq(x): # x in [0,pi/2]
    return I(max(0,dn(dn(math.sin(x.a)))),min(1,up(up(math.sin(min(x.b,1.5707963267948966))))) if x.b<1.5707 else 1)
def cstag():
    best=0
    for i in range(8000):
        a=I(dn(i*A0.b/8000),up((i+1)*A0.b/8000)); t=a/32*(1-I((a*sqrt(I(2))/sqrt(1+2*a*a)).a,1))**I(2)/(1+2*a*a) if i<80 else a/32*((1-a*sqrt(I(2))/sqrt(1+2*a*a))*(1-a*sqrt(I(2))/sqrt(1+2*a*a)))/(1+2*a*a); best=max(best,t.b)
    return I(0,best)
def Jsup():   # sup over a of (1/pi) int_0^{pi/a} (x/sin x)^4 min(1/256,(.1812/k)^2) dk, x=ka/2
    best=0; K=200
    for i in range(200):
        a=I(dn(.2+(A0.b-.2)*i/200),up(.2+(A0.b-.2)*(i+1)/200)); s=I(0)
        for j in range(K):
            x=I(dn(1.5707963267948966*j/K),up(1.5707963267948968*(j+1)/K)); q=x/I(max(sinq(x).a,1e-9),sinq(x).b) if j else I(1,1.0001)
            m=I(1)/256 if j==0 else I(0,min(1/256,((X('.1812')*a/(2*I(x.a)))*(X('.1812')*a/(2*I(x.a)))).b)); q=I(1,min(q.b,(I(x.b)/sinq(I(x.b))).b)); s=s+q*q*q*q*m*(PI/2/K)
        best=max(best,(s*2/(a*PI)).b)
    a=X('.2'); x0=X('1.4496')*a; r=x0/sinq(x0); K4=I(0)     # a <= .2: closed bound, increasing in a
    for j in range(1,400):
        x=I(up(1.5707963267948968*(j+1)/400)); q=x/sinq(x); K4=K4+(q*q*q*q-1)/(I(1.5707963267948966*j/400)*I(1.5707963267948966*j/400))*(PI/800)
    K4=K4+X('.7')*(PI/800); small=(r*r*r*r*X('.011326')+X('.011326')+X('.01642')*a*K4)/PI
    return I(0,max(best,small.b)),best,small.b
def f3(u): return u*u/(2*(1-u)*(1-u))
def lem2(S1,S2,G=None):
    G=S1-S2 if G is None else G; G=I(max(0,G.a),max(0,G.b))
    if G.b>=.25 or (3-2*G).a<=S1.b: return None
    s=I(0,(G/(1-2*G)).b); A=(S2-s*s)/2; B=S2-s*s-1
    return None if B.a<=0 else (s,I(sqrt(I(A.a)).a),I(sqrt(I(B.a)).a),S2-s*s)
def Rr(v,e,t):
    if t.b>=.55 or v.b>.04: return None
    r=.4
    for _ in range(60):
        q=I(r); r=min(r,((v*(1-q)+e*t*t/(1-q))/(1-q-t)).b); q=I(r)
        if SHARP: r=min(r,((v+3*q*q+(e*t*t+2*t*q*q)/((1-q)*(1-q)))/2).b)
    return I(0,r)
def step(D,nu):   # one step of the two-level rule; D = upper bounds (u,d,e1,e2,v); nu an interval containing 2+1/n
    u,d,e1,e2,v=[I(x) for x in D]; S1=(1+e1)*(2+u)*(2+u)/2; c=1-d; q2=1+c*c; S2=(1-v)*q2*q2/2; q=lem2(S1,S2,((1+e1)*(2-d+u)*(2-d+u)/2-S2) if SHARP and (2*(1-v)*c*q2-(1+e1)*(2+u)).a>=0 else None)
    if q is None: return None
    s,x0,x1,S=q; o=1-c**nu+u**I(2); w=x0**nu+x1**nu-s**I(2)
    if w.a<=(o*o).b: return None
    x=1-(s**I(2)+o*o)/x0**nu
    if x.a<=0: return None
    d1=I(0,(1-x).b); u1=(s/x0)*(s/x0); t1=(2+s*s)/(q2*q2); z=(1+v)/(1-v); t2=1-z*z/2
    w=2+s/x0; h=1-I(d1.b); k=1-sqrt(h); k=I(0,k.b)
    for _ in range(4 if SHARP else 1):
        T1=(1+e2)*w*w/2; T2=t2*(1+h)*(1+h); q=lem2(T1,T2,((1+e2)*(w-I(k.b))*(w-I(k.b))/2-T2) if SHARP and (4*t2*sqrt(h)*(1+h)-(1+e2)*w).a>=0 else None)
        if q is None: return None
        s2=q[0]; E1=2*(2+s2*s2)/((1+h)*(1+h))-1; r=Rr(v,I(0,E1.b),t1)
        if r is None: return None
        if SHARP: p=1-2*r*r/(1-v); t2=I(max(t2.a,(p*p/2).a))
    rp=2*r*r/(1-v); DD=E1+1-(1-rp)*(1-rp); h=1-rp; E2=4*DD/(h*h)+8*rp*rp*rp*rp/(h*h*h*h)
    u4=u*u*u*u; v4=1-S*S/((2+u4)*(2+u4)); c4=1+c*c*c*c; t4=(2+s*s*s*s)/(c4*c4); cc=1+(1-I(d1.b))*(1-I(d1.b)); e4=2*(2+s2*s2*s2*s2)/(cc*cc)-1; r4=Rr(I(0,v4.b),I(0,e4.b),t4)
    if r4 is None: return None
    rr=2*r4*r4/(1-I(0,v4.b)); return u1.b,d1.b,E1.b,E2.b,(1-(1-rr)*(1-rr)).b
def run(D,nu,stop=1e-4):
    seq=[D]
    while max(D)>stop:
        D=step(D,nu)
        if D is None or len(seq)>12: return None
        seq.append(D)
    return seq
SHARP=False
class Ring:
    def __init__(s,M,Th,lam,cst,JS): s.M=M; s.g2=1/(I(M)*I(M)); s.Th=X(Th); s.L0=X(lam)*I(M); s.L=I(s.L0.a,(s.L0+2*A0).b); s.b=s.Th/(s.g2*s.L); s.kn=I(1,(1+A0/s.L0).b); s.cst=cst; s.cS=JS+X('.067')/s.L0
    def R(s,mu,sp,eta):
        gL=s.g2*s.L*mu; D1=2*(1-X(eta))-X('.46')*gL-X(sp); D2=4*(1-X(eta))-X('.63')*gL-X(sp); assert D1.a>0
        r=sqrt(I(1)/16)+sqrt(s.cst); return (I(1)/16+r*r)/D1+4*s.cS/D2+X('1e-6'),D1
    def y(s,mu,sp,eta): return s.Th*s.g2*mu/4*s.R(mu,sp,eta)[0]             # b * delta for the ring of mu n links
    def eps(s): return 100*s.L0*s.L0*exp(-(MST*(s.L0-A0)))                  # finite size error of an energy
    def rho(s,t,mu,sp,eta):
        D1=s.R(mu,sp,eta)[1]; T=s.b*t; x=s.Th*mu*t*(1-s.g2/(4*D1)); lev=I(0)
        for j in range(1,12): lev=lev+2*exp(-(x*(j*(j+1))/2))
        lev=lev+I(0,1e-30); tau=X(eta)*T; LL=s.L*mu; sm=I(0)
        for j in range(0,600):
            w=sqrt(1+(4*I(j)/I(LL.b))*(4*I(j)/I(LL.b))); sm=sm+2*exp(-(I(tau.a)*w))
        sm=sm+exp(-I(tau.a)*600*4/I(LL.b))*I(LL.b)/I(tau.a); C=(1+sqrt(2*PI/(s.Th*mu*t)))*exp(2*sm); return lev+exp(-(T*(X(sp)-s.g2*LL/8)))*C
    def data(s,sp,eta):
        y=s.y(1,sp,eta); mu2=2*s.kn; y2=s.y(mu2,sp,eta); be=s.b*s.eps(); r1=s.rho(1,1,sp,eta); q=1+r1/2
        p=1-exp(-(2*y+4*be))/(q*q); o=(1-exp(-(y2/2+be))+s.rho(.5,mu2,sp,eta))*exp(y2/2+be/2)*(exp(y+3*be)*q)**s.kn
        p=I(p.b); o=I(o.b); Y=lambda z:((1-p)*z*z/2-1)/(z-1); s1=2-o; s2=2/(1-p); d=1-Y(s1); u=max((s1-1-Y(s1)).b,(s2-1-Y(s2)).b)
        D=y+2*be; e1=D*D+2*r1*r1; rr=s.rho(2,1,sp,eta); e2=4*D*D+2*rr*rr; v=2*s.rho(1,2,sp,eta); s.info=(y.b,r1.b,p.b,o.b,be.b); return u,d.b,e1.b,e2.b,v.b
def trans(D,nu):
    # ring N = 4 n_j - 2: (r,D) = (1-w0-w1, w0-w1) at b_j and at b_{j+1}, from the data D at (n_j,b_j).
    u,d,e1,e2,v=[I(0,x) for x in D]; uu,dd,EE1,EE2,vv=[I(x) for x in D]; S1=(1+EE1)*(2+uu)*(2+uu)/2; c=1-dd; q2=1+c*c; S2=(1-vv)*q2*q2/2; s,x0,x1,S=lem2(S1,S2)
    o=1-c**nu+uu**I(2); x=1-(s**I(2)+o*o)/x0**nu; d1=I((1-x).b); z=(1+vv)/(1-vv); t2=1-z*z/2
    s2=lem2((1+EE2)*(2+s/x0)*(2+s/x0)/2,t2*(2-d1)*(2-d1))[0]
    low=(S/2)*(S/2)/((1+uu*uu/2)*(1+uu*uu/2)); v5=I(0,max(0,(1-low).b)); c4=1+c*c*c*c; t=(2+s*s)/(c4*c4); cc=1+(1-d1)*(1-d1); e=I(0,(2*(2+s2*s2)/(cc*cc)-1).b); r=Rr(v5,e,t)
    Da=sqrt(I(0,(2*t-(1-r)*(1-r)).b)); rp=I(0,(2*r*r/(1-v5)).b); Db=sqrt(I(0,(1+e-(1-rp)*(1-rp)).b)); return r,I(0,Da.b),rp,I(0,Db.b)
def up4(seq,nu):
    seq=list(seq)
    while len(seq)<5: seq.append(step(seq[-1],nu))
    return seq[4]
def order(s,seq,nu):
    seq=list(seq)
    while len(seq)<8: seq.append(step(seq[-1],nu))
    best=None
    for sp in ('.3','.4','.45','.5','.6'):                        # start: ground doublet of the ring N_3 = 32 n - 2 at temperature zero, blocks of n links
        gL=s.g2*s.L*32
        if (2-X('.46')*gL-X(sp)).a<=.5: continue
        delta=s.y(32,sp,'0')/s.b; gap=min((gL*(1-s.g2*3)).a,(X(sp)-gL/8).a)
        if gap<=0: continue
        zeta=I(0,((delta+4*s.eps())/gap).b); sg=sqrt(1/(8*s.L0)); G=I(1)/4-X('1.5')*sg*sg-2*sqrt(zeta)*X('3.6')*sg-2*zeta
        if best is None or G.a>best: best=G.a
    if best is None: return None
    G=best; L_=[best]
    for j in (3,4,5):
        ra,Da,rb,Db=trans(seq[j],nu); ex=I(.5)-X('1.1')/I(2**(j+1))          # shortest gap over n_{j+1}
        A=lambda k,g:X('3.5')*I(0,seq[k][1])+3*I(0,seq[k][0])**g             # |<f>-C^2|
        def dm(k,r,D): return (2*(3*I(0,seq[k][0])**ex+X('2.2')*I(0,seq[k][1]))+2*r+2*D)/(1-r)     # |m0-m1| through S_{b_k}
        if j>3: G=(G-A(j,I(.9))-2*ra-Da*dm(j+1,ra,Da)/2).a                    # C_j^2 -> <f> on N_j at b_j -> G0(N_j)
        G=(I(G)-2*rb-Db*dm(j+1,ra,Da)/2-A(j+1,ex)).a; L_.append(G)           # G0(N_j) -> <f> at b_{j+1} -> C_{j+1}^2
    return L_,math.sqrt(max(0,G-1e-5))
if __name__=='__main__':
    bad=0; cst=cstag(); JS,a1,a2=Jsup(); print('c_st <= %.5f, J <= %.5f (cells %.5f, a<=.2: %.5f), m* >= %.4f'%(cst.b,JS.b,a1,a2,MST.a))
    if cst.b>.0032 or JS.b>.0092: bad=1; print('FAIL constants')
    for SHARP in (False,True):
        print('rule: '+('sharper form' if SHARP else 'simple form'))
        for M in (18,20,22,24.5,25,26,30,40,50,100,1000):
            s=Ring(M,'10.5','1.5',cst,JS); D=s.data('.15','.05'); nu=I(2,2.072 if M<25 else 2.046); seq=run(D,nu); k=1.
            while seq and k<8 and run(tuple(x*(k+.02) for x in D),nu): k+=.02
            print('M=%-5g y %.2e rho %.1e p %.2e o %.2e | u %.2e d %.2e e1 %.1e e2 %.1e v %.1e | %s'%((M,)+s.info[:4]+D+(('closes in %d steps, slack %.2f'%(len(seq)-1,k)) if seq else 'does not close',)))
            if M<25: continue
            if not seq: bad=1; print('FAIL: must close'); continue
            full=list(seq)
            while len(full)<5: full.append(step(full[-1],nu))
            un=(log(1/(2400*I(max(full[4]))))/(16*s.Th/X('1.5'))).a; q=order(s,seq,nu)
            print('        order: '+('not reached' if q is None else ' '.join('%.4f'%x for x in q[0])+'  e_0 >= %.3f'%q[1])+'; b*eps %.1e; gap and charge for all large rings >= %.3f g'%(s.info[4],un),flush=True)
            if SHARP and (q is None or q[1]<.478 or un<.17): bad=1; print('FAIL: order or gap')
    print('FAILED' if bad else 'ALL OK')
