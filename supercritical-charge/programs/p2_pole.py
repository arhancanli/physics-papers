"""Program 2 for resonance poles: no gamma, Bessel or Whittaker functions. Linear Dirac system carried by Taylor steps along
the rotated ray r=t e^{-i pi/4} (complex scaling) from |r|=t0, where b/a of the outgoing solution a v- + b v+ lies in a
backward invariant disc, down to |r|=R, then by two arcs to r=R. Krawczyk test in E: exactly one zero in the box.
Nominal constants 1/alpha=137.035999177, lambda=386.15926744 fm."""
import sys,time
from flint import arb,acb,acb_series,ctx
ctx.prec=int(sys.argv[1]) if len(sys.argv)>1 else 1000; ctx.cap=2; one=acb_series([1],2)
AI=arb("137.035999177"); LA=arb("386.15926744")
def n1(s): return sum((acb(s[i]).abs_upper() for i in range(2)),arb(0))
def pad(s,t): t=arb(0,arb(t).abs_upper()); return s+acb_series([acb(t,t)]*2,2)
def interior(E,R,z,k,c0,c2):
    A=(E+one)*acb(R)+acb(z*c0); B=(one-E)*acb(R)-acb(z*c0); zc=acb(z*c2); n0=1; N=80
    c=[None]*(N+1); c[0]=(one*acb(0),one*acb(0)); c[1]=(one,one*acb(0)) if k==-1 else (one*acb(0),one)
    G,F=c[1]
    for n in range(2,N+1):
        p,q=c[n-1]; g=A*q; f=B*p
        if n>2: p,q=c[n-3]; g=g+q*zc; f=f-p*zc
        c[n]=(g/acb(n+k),f/acb(n-k)); G=G+c[n][0]; F=F+c[n][1]
    r=(n1(A)+n1(B)+2*abs(z*c2))/(N-1); assert r<0.5
    t=sum((n1(c[n][0])+n1(c[n][1]) for n in (N,N-1,N-2)),arb(0))*3*r/(1-r)
    return pad(G,t),pad(F,t)
def tstep(G,F,E,z,k,r0,h,N=150,rot=None):
    """one Taylor step; rot: r=rot*t with t=r0 real, so that only A is multiplied by a complex number (less wrapping)"""
    ep=E+one; em=one-E
    if rot is not None: ep=ep*rot; em=em*rot
    r0=acb(r0); h=acb(h); g0,f0=G,F; gp=fp=None; SG,SF=G,F; ha=arb(abs(h).abs_upper()); ra=arb(abs(r0).abs_lower()); hn=acb(1)
    nA=(n1(ep)+n1(em)); nB=2*(z+1)
    for n in range(N):
        a=f0*ep*r0-g0*acb(k+n)+f0*acb(z); b=g0*em*r0-g0*acb(z)+f0*acb(k-n)
        if gp is not None: a=a+fp*ep*h; b=b+gp*em*h
        a=a*h/(r0*acb(n+1)); b=b*h/(r0*acb(n+1)); gp,fp=g0,f0; g0,f0=a,b; SG=SG+a; SF=SF+b
    rho=ha/ra*((nA*(arb(abs(r0).abs_upper())+ha)+nB+N)/(N+1)); assert rho<0.9,(str(rho),)
    M=(n1(g0)+n1(f0)+n1(gp)+n1(fp))*2*rho/(1-rho)
    return pad(SG,M),pad(SF,M)
def consts(Z,model,spec):
    z=arb(Z)/AI; R=arb(spec[1])*((arb(5)/2*arb(Z)).log()/3).exp()/LA if spec[0]=='A' else arb(spec[1])/LA if spec[0]=='F' else arb(spec[1])
    return (z,R)+((arb(3)/2,-arb(1)/2) if model=='ball' else (arb(1),arb(0)))
PH=lambda:(acb(0,-1)*arb.pi()/4).exp()
def lamb(E): return (E*E-one).sqrt()*acb(0,1)          # Im lam>0, Re lam<0 for Im E<0: second sheet
def geom(E0,z):
    """disc |E'-E0|<=sr: the unit disc |b/a|<=1 is backward invariant on the ray for all t>=t1"""
    sr=arb(1)/200; Eb=acb(E0)+acb(arb(0,sr),arb(0,sr)); lb=(Eb*Eb-1).sqrt()*acb(0,1); al=arb((lb*PH()).real.lower()); assert al>0
    kz=arb(abs(acb(z)/lb).abs_upper())+1; eta=arb(abs(Eb*z/lb).abs_upper()); t1=arb((arb("1.1")*(kz+eta)/al).abs_upper()).mid()
    assert 2*al*t1>2*kz+2*eta
    return sr,arb(t1),arb((t1+75/al).mid())
def carry(Y,E,z,k,path,r,rot=None):
    for tgt in path:
        Y=[tstep(g,f,E,z,k,r,tgt-r,rot=rot) for g,f in Y]; r=tgt
    return Y
def stage1(E0,Z,k,model,spec):
    """q=b/a at t1 as a jet at the thin point E0, from |q|<=1 at t0 (basis solutions carried apart)"""
    z,R,c0,c2=consts(Z,model,spec); sr,t1,t0=geom(E0,z); E=acb_series([acb(E0),1],2); lam=lamb(E); ep=E+one; ph=PH()
    n=int(float((t0-t1).mid())/3)+1; path=[(t0+(t1-t0)*(i+1)/n).mid() for i in range(n-1)]+[t1]
    Y=carry([(ep,-lam),(ep,lam)],E,z,k,path,t0,ph); half=acb(arb(1)/2)
    (a1,b1),(a2,b2)=[((g/ep-f/lam)*half,(g/ep+f/lam)*half) for g,f in Y]
    q0=acb_series([acb(arb(0,1),arb(0,1)),acb(arb(0,1/sr),arb(0,1/sr))],2)
    return b1/a1+q0*(b2*a1-b1*a2)/(a1*(a1+q0*a2)),t1,sr
def stage2(E0,q,t1,Z,k,model,spec):
    z,R,c0,c2=consts(Z,model,spec); E=acb_series([acb(E0),1],2); lam=lamb(E); ep=E+one; ph=PH(); t=t1; path=[]
    while True:
        dt=arb(min(float(t.mid())*0.3,2.0)); tn=t-dt
        if tn<R*arb("1.05"): break
        tn=tn.mid(); path.append(tn); t=tn
    arc=[acb(R)*PH(),acb(R)*(acb(0,-1)*arb.pi()/8).exp(),acb(R)]
    Y=carry([(ep+q*ep,q*lam-lam)],E,z,k,path,t1,ph); (G,F),=carry(Y,E,z,k,arc,ph*t)
    Gi,Fi=interior(E,R,z,k,c0,c2); return Gi*F-Fi*G
def pole(Z,k,model,spec,E,rad=1e-30):
    E=acb(E)
    for _ in range(12):
        q,t1,sr=stage1(E,Z,k,model,spec); w=stage2(E,q,t1,Z,k,model,spec); d=acb(w[0])/acb(w[1])
        if float(abs(d).abs_upper())<rad*0.01: break
        E=(E-d).mid()
    print('   [W err %.1e]'%float((abs(acb(w[0]).real.rad())/abs(acb(w[1]))).abs_upper()),end=' ')
    d=arb(rad); D=acb(arb(0,d),arb(0,d)); B=E+D; c=acb(w[1]).mid()
    # on the box: q(E')=q(E)+q'(E)(E'-E)+..., |q''|<=2/(sr-2 rad)^2<=3/sr^2 by Cauchy since |q|<=1 on the disc sr
    e2=arb((3/sr**2*2*d).abs_upper()); q1=acb(q[1])+acb(arb(0,e2),arb(0,e2)); qB=acb_series([acb(q[0])+q1*D,q1],2)
    wb=stage2(B,qB,t1,Z,k,model,spec); K=E-acb(w[0])/c+(1-acb(wb[1])/c)*D
    ok=bool(abs((K-E).real)<d) and bool(abs((K-E).imag)<d)
    return E,d,ok
if __name__=='__main__':
    print("START",flush=True); t=time.time()
    J=[(184,-1,'shell',('N','0.031'),(-1.3384493,-0.000259)),(171,-1,'ball',('A','1.2'),(-1.080453,-3.078e-8)),(172,-1,'ball',('A','1.2'),(-1.1445374,-3.111e-6)),
       (174,-1,'ball',('A','1.2'),(-1.27755,-0.0001175)),(176,-1,'ball',('A','1.2'),(-1.417034,-0.00062)),(180,-1,'ball',('A','1.2'),(-1.715905,-0.00335)),(184,-1,'ball',('A','1.2'),(-2.0417,-0.00835)),
       (184,1,'ball',('A','1.2'),(-1.111613,-5.1537e-7)),(186,1,'ball',('A','1.2'),(-1.279292,-0.00017867)),(190,1,'ball',('A','1.2'),(-1.632699,-0.0038079))]
    for Z,k,mod,spec,e in J:
        E,d,ok=pole(Z,k,mod,spec,acb(*e)); G=-2*E.imag; tau=arb("1.28808867e-21")/G
        print(f"Z={Z} k={k:+d} {mod} {spec}: E = {E.real.str(12,radius=False)} {E.imag.str(9,radius=False)} i  box +-{float(d):.1e} unique_zero={ok}  Gamma={(G*arb('510.99895')).str(4,radius=False)} keV lifetime={tau.str(3,radius=False)} s  [{time.time()-t:.0f}s]",flush=True)
    # control: mirror point above the real axis (first sheet) must not be a zero of the outgoing determinant
    E=acb(arb(-1.715905),arb(0.00335)); q,t1,sr=stage1(E,180,-1,'ball',('A','1.2')); w=stage2(E,q,t1,180,-1,'ball',('A','1.2'))
    print("control mirror point refused:",not acb(w[0]).contains(0),"|W/W'| =",abs(acb(w[0])/acb(w[1])).str(4,radius=False)); print("RESULT done")
