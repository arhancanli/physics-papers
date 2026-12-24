# Program two for Table 1 and Figure 1, written separately from program one: ball arithmetic (Arb), other method, no majorants. Only the part of a function f(h) that is even in h has a diagonal; it is expanded in y = (h/6)^2 and, for EVERY gauge field,
# |f(h)_xx| <= sum |a_n| p_2n with the return probabilities p_2n (exact integers); tail by Cauchy's estimate and Watson's constant. The condition (6.4) is checked on bisected cells in B.  usage: python3 two_table.py [control]; control as in program one.
import sys, os, json, time, math, resource, bisect
from fractions import Fraction as Fr
from flint import arb, arb_poly, ctx
ctx.prec = 160
t0=time.time()
def A(q): q=Fr(q); return arb(q.numerator)/arb(q.denominator)
def hi(a): return arb(a.upper())
def lo(a): return arb(a.lower())
N=10000; CONTROL='control' in sys.argv[1:]; bad_=0
pi=arb.pi()
W=arb(6).sqrt()/(32*pi**3)*(arb(1)/24).gamma()*(arb(5)/24).gamma()*(arb(7)/24).gamma()*(arb(11)/24).gamma()   # = 6 g(0)
def walk(N):
    u0,u1=1,3; p=[arb(1)]; cb=arb(1); n9=arb(1)
    for n in range(1,N):
        # u1 = u_n ; p_2n = C(2n,n) u_n / 36^n
        cb=cb*(2*n-1)/(2*n); n9=n9/9
        p.append(cb*n9*arb(u1))
        u0,u1=u1,((10*n*n+10*n+3)*u1-9*n*n*u0)//((n+1)**2)
    return p
p=walk(N); tau=hi(W-sum(p,arb(0)))
assert abs(float(p[1])-1/6)<1e-15 and abs(float(p[2])-90/1296)<1e-15 and float(tau)>0
print('6g(0)=',W.str(12),' N=',N,' tail mass',tau.str(4),' %.0fs'%(time.time()-t0),flush=True)
def binser(e,z,N):   # (1+z y)^e
    c=[arb(1)]; 
    for n in range(1,N): c.append(c[-1]*z*(e-(n-1))/n)
    return arb_poly(c)
half=arb(1)/2
def trunc(P): return arb_poly(P.coeffs()[:N])
def coef(P):
    c=P.coeffs(); return c+[arb(0)]*(N-len(c))
def run(key,c,rr,P):
    global bad_
    T,g2=key.split(','); T=A(T); g2=A(g2)
    s,be,mu2,jp,y0=[A(P[k]) for k in ('s','beta','mu2','jp','y0')]
    assert 0<float(be)<=1/6 and float(y0)>1
    c0=1-3*be; c1=be/2; ka=c0**2+c1**2/mu2; a0=c0**2/6; a1=2*c0*c1+6*c1**2; aa=a1/a0; b=36*mu2; j=arb(12).sqrt()
    K1=(jp/(ka*a0)).sqrt()                                   # S = K1 [(1+by)(y0-y)/(1+aa y)]^(1/2)
    Sv=lambda y: K1*((1+b*y)*(y0-y)/(1+aa*y)).sqrt()
    mSv=lambda y: ((1+b*y)*(1+aa*y)/(y0-y)).sqrt()/K1
    th=hi(1+T*mSv(arb(1))); assert (s*th<1)                 # c increases with x and m/S with y: maximum at x=1
    # Sb^2: S^2 = linear + D/(1+aa y); D>0 iff b<aa: convex -> end points; else concave -> value at 1/6
    if (b<aa): Sb2=(5*Sv(arb(0))**2+Sv(arb(1))**2)/6; cv='convex'
    else:
        assert b>aa; Sb2=Sv(arb(1)/6)**2; cv='concave'
    cs=1/(2*Sb2.sqrt()); r=min(float(c0+c1*j),float(cs/be))*(1-1e-12); r=arb(r); assert r*be<=cs
    G=r*c0-r*r/2+r*c1*j; assert G>0
    sq=lambda e,z: binser(e,z,N)
    r_b=sq(half,b); y0h=arb_poly([y0.sqrt()])*sq(half,-1/y0); y0m=arb_poly([1/y0.sqrt()])*sq(-half,-1/y0)
    phS=trunc(trunc(r_b*y0h)*sq(-half,aa))*arb_poly([K1]); phM=trunc(trunc(r_b*sq(half,aa))*y0m)*arb_poly([1/K1])
    # Cauchy: |coef_n| <= M rho^-n
    q=0.98/max(float(aa),float(b)); 
    if q>=float(y0): rho=y0; m1=arb('1.181')/y0.sqrt()      # mean of |1-e^{it}|^(-1/2) = Gamma(1/2)/Gamma(3/4)^2 = 1.18034
    else: rho=arb(q); m1=1/(y0-rho).sqrt()
    assert rho>1 and arb(half).gamma()/(arb(3)/4).gamma()**2<arb('1.181')
    MS=K1*((1+b*rho)*(y0+rho)/(1-aa*rho)).sqrt(); MM=((1+b*rho)*(1+aa*rho)).sqrt()*m1/K1
    geo=rho**(-N)/(1-1/rho)                                  # sum_{n>=N} rho^-n
    pol=lambda q,z: sum((ck*z**i for i,ck in enumerate(q)),arb(0))
    def cum(terms):     # terms: list (poly coeff list, 'S','M','1'); returns coefs of (sum)/(1-y), value at y=1, bound of all |coef| with n>=N
        tot=arb_poly([0]); v1=arb(0); tail=arb(0)
        for q,w in terms:
            Q=arb_poly(q); v1+=pol(q,arb(1))*{'S':Sv(arb(1)),'M':mSv(arb(1)),'1':arb(1)}[w]
            if w=='1': tot+=Q
            else:
                tot+=trunc(Q*(phS if w=='S' else phM)); tail+=pol(q,rho)*(MS if w=='S' else MM)*geo
        out=[]; acc=arb(0)
        for x in coef(tot): acc+=x; out.append(acc)
        return out,hi(abs(v1)+tail),coef(tot)
    # F1 even = (1/4)[ka S a + 2T a + T^2 (m/S)/6]/(1-y)
    f1,t1,_=cum([([ka*a0/4,ka*a1/4],'S'),([T*a0/2,T*a1/2],'1'),([T*T/24],'M')])
    F1=hi(sum((abs(x)*w for x,w in zip(f1,p)),arb(0))+t1*tau)
    cm=coef(phM); mSm=hi(sum((abs(x)*w for x,w in zip(cm,p)),arb(0))+MM*geo*p[N-1])   # <m/S>, p_2n decreasing
    neg=sum(1 for x in cm if not x>=0),sum(1 for x in f1 if not x>=0)
    F2=hi(j*mSm/4); mh=hi(mSm/2)
    # J(kap)=<H/(36(1-x)(k-x))>, k=1+kap/6: (1/144) <Q/((1-y)(k^2-y))>, Q=(ka S+2T) n1 + T^2 (m/S)(k+y), n1=(c0^2+36c1^2 y)(k+y)+12c0c1(1+k)y
    A0=c0**2; A2=36*c1**2; A1=12*c0*c1
    qk=[A0,A2+A1]; q0=[arb(0),A0+A1,A2]
    mk=lambda q:[(([ka*z for z in q]),'S'),([2*T*z for z in q],'1')]
    C1,tC1,_=cum(mk(qk)+[([T*T],'M')]); C0,tC0,_=cum(mk(q0)+[([arb(0),T*T],'M')])
    def J(kap):
        k=1+kap/6; ik=1/k**2; B=arb(0); S_=arb(0)
        for n in range(N):
            B=(B+C0[n]+k*C1[n])*ik; S_+=abs(B)*p[n]
        tb=hi(abs(B)).max(hi((tC0+k*tC1)/(k**2-1)))
        return hi((S_+tb*tau)/144)
    c=A(c if isinstance(c,Fr) else str(c)); r_=A(str(rr)); assert 0<float(r_)<1
    kmin=1e-4
    kaps=[]; x=kmin
    while x<12: kaps.append(arb(x)); x*=1.25
    Js=[J(k) for k in kaps]; Jf=[float(x) for x in Js]; kf=[float(x) for x in kaps]
    pre=hi(s*th/(1-s*th))
    def psi(t):
        tf=float(t); i=min(range(len(kf)),key=lambda i:(kf[i]+tf)*Jf[i]); u=1+s*t*mh
        return lo(G/u-arb(3)/2*r*be*u.log()-F1-F2-pre*(kaps[i]+t)*Js[i])
    v0=lo(G-F1-F2)                                          # psi(0)
    ts=[arb(0)]; Ps=[arb(0)]; sl=[]; t=min(1e-5,1e-3*float(g2*c)); last=None
    while t<8.5:
        ta=arb(t); q=psi(ta)
        if last is not None and not q<=last: q=last
        if not q>0: break
        sl.append(lo(s*q)); Ps.append(lo(Ps[-1]+(ta-ts[-1])*sl[-1])); ts.append(ta); last=q; t*=1.02
    ts_f=[float(x) for x in ts]
    def Psi(y):   # y exact and >= 0
        i=bisect.bisect_right(ts_f,float(y))-1
        while not ts[i]<=y: i-=1
        i=min(i,len(sl)) 
        return Ps[-1] if i>=len(sl) else lo(Ps[i]+(y-ts[i])*sl[i])
    # flux step. For 0<=B<=B0: mu_r(B)>=rB (by hand: B/4<=(1-r)/(1+r)) and Psi(rB)>=cB (concave, checked at the end point)
    i0=max([i for i in range(1,len(ts)) if Ps[i]>=c*ts[i]/r_] or [0])
    if i0==0: bad_+=1; print('REFUSED   T = %s, g^2 = %s: c >= %.6f (first cell)'%(key.split(',')[0],key.split(',')[1],float(c)),flush=True); return
    B0=(ts[i0]/r_).min(4*(1-r_)/(1+r_)); B0=lo(B0)
    def murlow(B):
        v=None
        for jj in range(4):
            al=B/4+jj*pi/2; w=lo(4*(1-al.cos()+r_*al.sin())); v=w if v is None else v.min(w)
        return lo(v)
    low=4*(c/r_)*((1+r_**2).sqrt()-1)
    Bend=float((g2*c+((g2*c)**2+2*g2*low).sqrt()))*(1+1e-9); assert arb(Bend)**2/(2*g2)-c*arb(Bend)>=low and arb(Bend)>=g2*c
    stack=[(float(B0)*(1-1e-15),Bend)]; assert arb(stack[0][0])<=B0; cells=0; bad=0; marg=1e9
    while stack:
        x,z=stack.pop(); mid=arb((x+z)/2,(z-x)/2*(1+1e-12)+1e-300)
        m=murlow(mid); 
        P1=(lo(c*m/r_) if m<0 else (Psi(m).min(lo(c*m/r_)) if m>=0 else lo(c*m/r_).min(arb(0))))
        f=P1+arb(x)**2/(2*g2)-c*arb(z)
        if f>=0: cells+=1; marg=min(marg,float(f.lower())/(float(c)*z)); continue
        if z-x<1e-9*z or cells>200000: bad+=1; break
        w=(x+z)/2; stack+= [(x,w),(w,z)]
    ok=bad==0
    bad_+=not ok; print(('CERTIFIED ' if ok else 'REFUSED   ')+'T = %s, g^2 = %s: c >= %.6f, H_0 >= %.6f | psi(0) >= %.5f, Theta_0 <= %.4f, slope for g -> 0 %.4f, cells in B %d, smallest relative margin %.1e, %.0f s'%(key.split(',')[0],key.split(',')[1],float(c),float((g2*c).mid()),float(v0),float(th),float(v0/th),cells,marg,time.time()-t0),flush=True)
rows=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'table.json')))
if CONTROL: rows=[o for o in rows if o['T'] in ('0','0.2','0.4','0.6') and o['g2'] in ('1','100')]
for o in rows: run(o['T']+','+o['g2'],Fr(o['c'])*(Fr(23,20) if CONTROL else 1),o['r'],o)
print("RESULT two_table: %d refused, memory %.0f MB"%(bad_,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
sys.exit(1 if bad_ else 0)
