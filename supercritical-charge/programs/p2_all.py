"""Program 2 for EVERY Z of a range: no gamma, Bessel, Whittaker or Frobenius functions, no phase function.
m(r)=F/G is carried from infinity to the nuclear radius by 2x2 transition matrices (Taylor steps):
 (a) on the ray r=t e^{-i pi/4} from a trap disc of the outgoing solution, (b) by chords to the real axis at rho1 (outer
 turning point), (c) along the real axis to R, where log Im m is carried by the exact flux identity
 Im m(r0)=Im m(r1)/|M11+M12 m(r1)|^2, so that an exponentially small imaginary part keeps its relative accuracy.
On a box (E in X, Z in ZZ): W(E)=m_out(R)-m_in(R); real root E_r of Re W; W(E)=i B(E_r)+(E-E_r) w, w in W'(X):
the map E -> E_r - i B/w sends X into its interior => exactly one zero of W in X (Brouwer; W' has no zero in the convex X).
Output per box: c1 <= -Im E*/T(Re E*) <= c2, T(E)=exp(-2 pi (zeta|E|/k-g)), k=sqrt(E^2-1), g=sqrt(zeta^2-1)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,time,math
from flint import arb,acb,acb_series,ctx
CAP=4; ctx.prec=100; ctx.cap=CAP; one=acb_series([1],CAP); zero=acb_series([0],CAP)      # jets in E up to order 3
AI=arb("137.035999177","0.0000002"); LA=arb("386.15926744","0.0000012"); pi=arb.pi(); ROT=(acb(0,-1)*pi/4).exp()
SS,TH,NT=2.0,0.2,20                      # step size: h=min(TH,SS/S) r, Taylor order NT
def S2(*a): return acb_series([acb(x) for x in a],CAP)
def up(x): return arb(arb(x).abs_upper())
WT=[arb(1)]                               # weight w of the submultiplicative jet norm sum w^j |s_j|
def n1(s):
    t=up(acb(s[CAP-1]).abs_upper())
    for j in range(CAP-2,-1,-1): t=t*WT[0]+up(acb(s[j]).abs_upper())
    return t
def cb(t): t=arb(0,up(t)); return acb(t,t)
def padj(s,t): return s+S2(*[cb(t/WT[0]**j) for j in range(CAP)])
def resym(s): return S2(*[acb(s[j]).real for j in range(CAP)])
def interior(E,R,z,k,c0,c2,N=60):
    """m_in=F/G at R by the power series of the regular solution (jets in E)"""
    A=(E+one)*acb(R)+acb(z*c0); B=(one-E)*acb(R)-acb(z*c0); zc=acb(z*c2); c=[(zero,zero),(one,zero) if k==-1 else (zero,one)]
    G,F=c[1]
    for n in range(2,N+1):
        p,q=c[n-1]; g=A*q; f=B*p
        if n>2: p,q=c[n-3]; g=g+q*zc; f=f-p*zc
        c.append((g/acb(n+k),f/acb(n-k))); G=G+c[n][0]; F=F+c[n][1]
    r=(n1(A)+n1(B)+2*abs(z*c2))/(N-1); assert r<0.5
    t=sum((n1(c[n][0])+n1(c[n][1]) for n in (N,N-1,N-2)),arb(0))*3*r/(1-r)
    return padj(F,t)/padj(G,t)
def tmat(ep,em,z,k,r0,h,sc,N=None):
    """transition matrix r0 -> r0+h; F=sc*F~ balances the two equations; tail: |c_(n+1)|<=rho max(|c_n|,|c_(n-1)|) for n>=N"""
    N=N or NT; r0=acb(r0); h=acb(h); a1=ep*acb(sc); a0=acb(z*sc); b1=em/acb(sc); b0=acb(z/sc); ha=up(h.abs_upper()); ra=arb(r0.abs_lower()); rb=up(r0.abs_upper())
    nA=n1(a1)+n1(b1); nB=up(z*(sc+1/arb(sc)))+2; rho=ha/ra*((nA*(rb+ha)+nB+N)/(N+1)); assert rho<0.95,'step'
    q=h/r0; A1=a1*r0; B1=b1*r0; Ah=a1*h; Bh=b1*h; out=[]
    for g0,f0 in ((one,zero),(zero,one)):
        SG,SF=g0,f0; gp=fp=None
        for n in range(N):
            a=f0*A1-g0*acb(k+n)+f0*a0; b=g0*B1-g0*b0+f0*acb(k-n)
            if gp is not None: a=a+fp*Ah; b=b+gp*Bh
            w=q/acb(n+1); gp,fp=g0,f0; g0,f0=a*w,b*w; SG=SG+g0; SF=SF+f0
        t=(n1(g0)+n1(f0)+n1(gp)+n1(fp))*2*rho/(1-rho); out+=[padj(SG,t),padj(SF,t)]
    a,b,c,d=out; return a,b*acb(sc),c/acb(sc),d            # M11,M21,M12,M22 of (G,F)
def disc(s,extra=None):
    """series of balls -> (exact centre series, radii of discs in the complex plane)"""
    c=[acb(s[j]).mid() for j in range(CAP)]; return S2(*c),[up((acb(s[j])-c[j]).abs_upper())+(extra[j] if extra else 0) for j in range(CAP)]
def ser(m): return m[0]+S2(*[cb(r) for r in m[1]])
def mob(M,m):
    """m -> (M21+M22 m)/(M11+M12 m) = (M21+M22 C)/(M11+M12 C)+eta/((M11+M12 C)(M11+M12 m)), C centre, eta=m-C, det M=1 exactly
    (the system has trace 0); the errors are carried as discs, so a rotation of the complex plane does not enlarge them"""
    a,b,c,d=M; C,rh=m; Dc=a+c*C; K=one/(Dc*(Dc+c*S2(*[cb(r) for r in rh]))); ka=[up(acb(K[j]).abs_upper()) for j in range(CAP)]
    return disc((b+d*C)/Dc,[up(sum((ka[j-i]*rh[i] for i in range(j+1)),arb(0))) for j in range(CAP)])
def logT(E,z):
    k=(E*E-one).sqrt(); return -(E*acb(-z)/k-acb((z*z-1).sqrt()))*acb(2*pi)
def size(E0,z,r):
    p=-E0; a=abs(z/r-(p-1)); b=abs(p+1-z/r); sc=math.sqrt(max(b,1e-3)/max(a,(p-1)/4,1e-6)); S=((p-1)*sc+(p+1)/sc)*r*1.3+z*(sc+1/sc)+2
    return sc,min(TH,SS/S)
def carry(E0,X,Z,k,model,spec,flux=True):
    """X: acb ball for E (thin or box), Z: arb ball. Returns W=m_out-m_in (jet), log Im m_out for real E (jet), zeta"""
    z=Z/AI; R=arb(spec[1])*((arb(5)/2*Z).log()/3).exp()/LA if spec[0]=='A' else arb(spec[1])/LA; c0,c2=(arb(3)/2,-arb(1)/2) if model=='ball' else (arb(1),arb(0))
    E=S2(X,1); ep=E+one; em=one-E; zf=float(z.mid()); p=-E0; kf=math.sqrt(p*p-1); g2=zf*zf-1
    WT[0]=arb((p-1)/4); rho1=1.05*(zf*p+math.sqrt(zf*zf*p*p-kf*kf*g2))/kf**2
    # G=(1+E)(a+b), F=lam(b-a), lam=i sqrt(E^2-1), q=b/a: r q'=(2 lam r-2 zE/lam) q-C-D q^2, C=k+z/lam, D=z/lam-k.
    # q=q0+d, q0=C/(2 lam r-2 zE/lam): |d|<=qr is invariant for decreasing t=|r| (all t>=t0, all E in X+disc sr) if
    # 2 al qr > 2 er qr/t+kz(|q0|+qr)^2/t+2|lam||q0|^2/|C|; |q0| falls with t once t>eta/|lam|
    sr=(p-1)/20; Xb=X+acb(arb(0,sr),arb(0,sr)); Em=Xb.mid(); rX=up((Xb-Em).abs_upper()); pm=-Em.real
    dk=up(rX*(up(Em.abs_upper())+rX)/((pm+1-rX)*(pm-1-rX)).sqrt()); km=(Em*Em-1).sqrt(); lb=acb(km.real+arb(0,dk),km.imag+arb(0,dk))*acb(0,1)   # |dk/dE|=|E|/|k|
    al=arb((lb*ROT).real.lower()); assert al>0
    wb=Xb*z/lb; er=up(wb.real); eta=up(wb.abs_upper()); lu=up(lb.abs_upper()); ll=arb(lb.abs_lower()); Cb=acb(k)+acb(z)/lb; kz=up((acb(z)/lb).abs_upper())+1
    t0=arb(rho1+12/kf); assert t0>eta/ll; q0b=up((Cb/((lb*ROT*t0-wb)*2)).abs_upper()); cl=arb(Cb.abs_lower()); qr=arb("0.0001")
    for _ in range(30): qr=up((2*er*qr/t0+kz*(q0b+qr)**2/t0+2*lu*q0b*q0b/cl)/(2*al)*arb("1.05"))
    assert qr<arb("0.3") and 2*al*qr>2*er*qr/t0+kz*(q0b+qr)**2/t0+2*lu*q0b*q0b/cl
    lam=(E*E-one).sqrt()*acb(0,1); q=(one*acb(k)+one*acb(z)/lam)/((lam*ROT*acb(t0)-E*acb(z)/lam)*acb(2))
    q=q+S2(*[cb(qr/arb(sr)**j) for j in range(CAP)]); m=disc((q-one)*lam/(ep*(one+q))); n=0; t0=float(t0)
    t=t0; epr=ep*ROT; emr=em*ROT
    while t>rho1:
        sc,th=size(E0,zf,t); tn=max(rho1,t*(1-th)); m=mob(tmat(epr,emr,z,k,arb(t),arb(tn)-arb(t),sc),m); t=tn; n+=1
    sc,th=size(E0,zf,rho1); na=int(0.7854/th)+1; r=acb(rho1)*ROT
    for i in range(1,na+1):
        rn=acb(arb(rho1)) if i==na else (acb(rho1)*(acb(0,-1)*pi/4*(na-i)/na).exp()).mid()
        m=mob(tmat(ep,em,z,k,r,rn-r,sc),m); r=rn; n+=1
    ms=ser(m); B1=S2(*[acb(ms[j]).imag for j in range(CAP)]); assert acb(B1[0]).real>0; LB=B1.log(); r=rho1; Rf=float(R.mid())
    while True:
        sc,th=size(E0,zf,r); rn=r*(1-th); last=rn<=Rf*1.02
        M=tmat(ep,em,z,k,arb(r),(R if last else arb(rn))-arb(r),sc); a,c=resym(M[0]),resym(M[2]); A=resym(ser(m))
        if flux: Dr=a+c*A; Di=c*LB.exp(); LB=resym(LB-(Dr*Dr+Di*Di).log())
        m=mob(M,m); r=rn; n+=1
        if last: break
    return ser(m)-interior(E,R,z,k,c0,c2),LB,z,n
def box(Za,Zb,Eg,k,model,spec,TIGHT,he=None):
    """he: half-width of the real interval; if it is not given the program chooses it so that the zero of Re W fits"""
    global SS,TH,NT
    ZZ=arb((Za+Zb)/2,(Zb-Za)/2*(1+1e-9)+1e-12); SS,TH,NT=S1; W,LB,z,n=carry(Eg,acb(Eg),ZZ,k,model,spec)
    s0=acb(W[0]).real; d0=float(acb(W[1]).real.mid()); assert d0>0,'slope'; ctr=-float(s0.mid())/d0
    he=he or 1.12*float(s0.abs_upper())/d0+1e-12; p=-Eg; assert he<(p-1)/6,'edge'; h=arb(he)*(1+arb(10)**-9)
    LL=LB-logT(S2(Eg,1),z); EE=arb(Eg)+arb(0,h); lT=logT(S2(EE,1),z)
    Bm=float(up((acb(lT[0]).real+acb(LL[0]).real).exp()))*1.0000001; dl=2.0*Bm/d0+1e-300; assert dl<(p-1)/20,'disc'
    e=acb(arb(0,h+arb(dl)),arb(0,dl)); er=arb(0,h); SS,TH,NT=SX; one_run=dl<0.1*he
    V,LX,_,_=carry(Eg,acb(Eg)+e,ZZ,k,model,spec,one_run)
    if not one_run: LX=carry(Eg,acb(EE),ZZ,k,model,spec)[1]
    D=acb(W[1])+acb(W[2])*e*2+acb(V[3])*e*e*3; Dr=D.real; assert Dr>0,'slope box'          # W' on X (Taylor, Lagrange form along segments)
    assert not (s0-arb(Dr.upper())*h>0 or s0+arb(Dr.upper())*h<0),'no zero'      # certificate: Re W has no zero in the interval
    assert s0-arb(Dr.lower())*h<0 and s0+arb(Dr.lower())*h>0,'sign'
    L3=acb(LX[3]).real-acb(lT[3]).real; L=acb(LL[0]).real+acb(LL[1]).real*er+acb(LL[2]).real*er*er+L3*er*er*er; inv=1/D
    Bu=up((acb(lT[0]).real+L).exp()); shift=Bu*up(inv.abs_upper()); assert shift<arb(dl),'inside'
    kl=((arb(Eg)+h+arb(dl))**2-1).sqrt(); s=2*pi*z/kl**3*Bu*up(inv.imag)
    c=L.exp()*inv.real; c1=arb((c*(-s).exp()).lower()); c2=arb((c*s.exp()).upper()); assert c1>0 and c2/c1<TIGHT,'tight'
    return float(c1)*(1-1e-15),float(c2)*(1+1e-15),Eg-he,Eg+he,ctr,float(Dr.lower()),float(Dr.upper()),n,dl
def cbox(Za,Zb,E1,k,model,spec,TIGHT,rr=None):
    """larger T: W expanded at the complex centre E1; interval Newton E1-W(E1)/W'(X) inside X => exactly one zero in X"""
    global SS,TH,NT
    ZZ=arb((Za+Zb)/2,(Zb-Za)/2*(1+1e-9)+1e-12); SS,TH,NT=S1; Eg=E1.real; C=acb(E1.real,E1.imag); W,_,z,n=carry(Eg,C,ZZ,k,model,spec,False)
    w0=acb(W[0]); w1=acb(W[1]); q=w0/w1; ctr=-complex(float(q.real.mid()),float(q.imag.mid())); rr=rr or 1.15*float(q.abs_upper())+1e-12; assert rr<(-1-Eg)/20,'disc'
    e=acb(arb(0,rr),arb(0,rr)); SS,TH,NT=SX; V,_,_,_=carry(Eg,C+e,ZZ,k,model,spec,False); D=w1+acb(W[2])*e*2+acb(V[3])*e*e*3; assert D.real>0,'slope box'
    N=-w0/D; assert not (arb(N.real.abs_lower())>rr or arb(N.imag.abs_lower())>rr),'no zero'      # certificate: every zero of W in X lies in E1+N
    assert up(N.real)<arb(rr) and up(N.imag)<arb(rr),'inside'; N=C+N; im=-N.imag; assert im>0
    c=im/acb(logT(S2(N.real,1),z)[0]).real.exp(); c1=arb(c.lower()); c2=arb(c.upper()); assert c1>0 and c2/c1<TIGHT,'tight'
    return float(c1)*(1-1e-15),float(c2)*(1+1e-15),float(N.real.lower())-1e-15,float(N.real.upper())+1e-15,ctr,float(D.real.lower()),float(D.real.upper()),n,rr
S1=(3.0,0.25,26); SX=(2.0,0.2,20)
RUNS={'1sA':(('A','1.2'),-1,169.70646),'2pA':(('A','1.2'),1,182.62685),'1sF':(('F','9'),-1,169.6836),'2pF':(('F','9'),1,182.1535)}
def root(Z,k,model,spec,E):
    """floating Newton for the pole (complex E), or for the real root while Im E is far below the accuracy"""
    global SS,TH,NT
    SS,TH,NT=S1; E=complex(E)
    for _ in range(40):
        W,_,_,_=carry(E.real,acb(E.real,E.imag),arb(Z),k,model,spec,False); d=acb(W[0])/acb(W[1]); d=complex(float(d.real.mid()),float(d.imag.mid()))
        if abs(d)>(-1-E.real)*0.4: d*=(-1-E.real)*0.4/abs(d)
        E-=d
        if E.imag>0: E=complex(E.real,0)
        if abs(d)<1e-11: return E
def run(key,Za,Zb,out,TIGHT=1.25,hmax=0.05,h=0.002):
    spec,k,Z0=RUNS[key]; t0=time.time(); Z=Za; ZE=root(Z,k,'ball',spec,-1-0.0625*(Za-Z0)-0.0011*(Za-Z0)**2); sl=(root(Z+1e-3,k,'ball',spec,ZE-7e-5)-ZE)/1e-3; n=[0,0]; why={}; C=[9,0]; lastc=0
    print(f"START {key} [{Za},{Zb}] pole({Za})~{ZE:.9g} slope {sl:.4f}",flush=True); f=open(out,'w')
    while Z<Zb:
        Zn=min(Z+h,Zb); r=None; Em=ZE+sl*(Zn-Z)/2
        for typ in ((0,1) if -ZE.imag>1e-5 else (0,)):
            if typ==0 and -ZE.imag>3e-3: continue
            try: r=box(Z,Zn,Em.real,k,'ball',spec,TIGHT) if typ==0 else cbox(Z,Zn,Em,k,'ball',spec,TIGHT); break
            except (AssertionError,ZeroDivisionError,ValueError) as e: s=str(typ)+str(e)[:12]; why[s]=why.get(s,0)+1
        if r is None:
            h/=1.5
            if h<1e-7: print("FAIL at",Z,h,why); return
            continue
        f.write(f"{Z!r} {Zn!r} {r[2]!r} {r[3]!r} {r[0]!r} {r[1]!r} {'RC'[typ]}\n"); f.flush(); n[typ]+=1; C=[min(C[0],r[0]),max(C[1],r[1])]
        E2=Em+r[4]; E2=E2 if typ else complex(E2.real,-math.sqrt(r[0]*r[1])*math.exp(float(acb(logT(S2(E2.real,1),arb((Z+Zn)/2)/AI)[0]).real.mid())))
        if Zn-Z>1e-5: sl=2*(E2-ZE)/(Zn-Z)
        ZE=E2+sl*(Zn-Z)/2
        if sum(n)%100==1: print(f"  Z=[{Z:.5f},{Zn:.5f}] Re in [{r[2]:.7f},{r[3]:.7f}] W' in [{r[5]:.4f},{r[6]:.4f}] c in [{r[0]:.4f},{r[1]:.4f}] steps {r[7]} type {'RC'[typ]} {time.time()-t0:.0f}s",flush=True)
        Z=Zn; h=min(h*1.2,hmax)
    print(f"RESULT {key}: for every Z in [{Za},{Zb}] exactly one pole in its box; boxes {n[0]} real-axis, {n[1]} complex; c in [{C[0]:.5f},{C[1]:.5f}]; refused tries {why}; {time.time()-t0:.0f} s",flush=True)
if __name__=='__main__': run(sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),sys.argv[4])
