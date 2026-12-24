# Program one of the certificate for Theorem 4 (ball arithmetic of python-flint in every step).
# usage: program_one.py eps tau Kx Kz P r1 [r0]     reference run: program_one.py 3 0.1 30 30 125 1.0492 1.0490   (about 100 s, 115 MB)
# What it encloses, in the notation of the paper: the eigenvalue mu=sigma+i nu (Krawczyk test), all coefficients v_{p,j} with p<=P (6x6 solves; success proves (NR) for p<=P),
# the remainder Res (orders P+1..2P), a lower bound g_m of gbar on the strip r<=r1, the matrix M and vector b of Section 6, a positive z with Mz+b<z,
# the upper end (Xbar(b)-Xbar(a)<-2z_x at r=r1) and, if r0 is given, the lower end (Jbar>=j0>N_J for r<=r0).
# Any failed test ends with a line RESULT ... FAIL and exit status 1.
import sys, time, resource
from flint import acb, arb, acb_mat, arb_mat, acb_poly, fmpq, ctx
ctx.prec=max(1000,300+10*int(sys.argv[5])) if len(sys.argv)>5 else 1000
Q=lambda s: arb(fmpq(*map(int,(s.split('/')+['1'])[:2]))) if '/' in s else (lambda a,b: arb(fmpq(int(a+b),10**len(b))))(*((s.split('.')+[''])[:2]))
I=acb(0,1); up=lambda x: arb(x.upper()) if isinstance(x,arb) else x
def main(a):
    t0=time.time(); eps,tau,Kx,Kz=[Q(s) for s in a[:4]]; P=int(a[4]); r1=Q(a[5]); f=1/tau
    k=(Kx*Kx+Kz*Kz).sqrt(); nx,nz=Kx/k,Kz/k; D=(1+eps)**2+tau**2
    ux,uy,wx,wy=2*eps*tau/D,-(1+eps*tau**2/D)/(1+eps),-2*tau/D,-(1-tau**2/D)/(1+eps)
    Vn0,Vm0,Vy0,Um0,Uy0,c0=nx*wx,nz*wx,wy,nz*ux,uy,nx*ux; g0=c0-Vn0
    qm=-eps*f*(Vm0-Um0); qy=-eps*f*(Vy0-Uy0)       # q = A U0 + f0 (equilibrium)
    assert (2*nz*(Uy0+1)-qm).contains(0) and (-(nx*c0+nz*Um0)/2-qy).contains(0) and (2*nx*Vy0-f*(Vn0-c0)).contains(0)
    def Z(mu,j):
        ik=I*j*k; c=-eps if j==0 else arb(0); z=acb(0)
        return [[mu,acb(-1),z,z,z,z],[z,mu+f-c*f,z,acb(-2*nx),z,z],[z,z,mu+f,acb(-2*nz),acb(-f),z],[z,acb(nx/2),acb(nz/2),mu+f,z,acb(-f)],
                [-ik*qm,z,acb(-eps*f),z,mu+g0*ik+eps*f,acb(-2*nz)],[-ik*qy,acb(nx*c/2),z,acb(-eps*f),acb(nz/2),mu+g0*ik+eps*f]]
    # eigenpair: numpy start, Newton, Krawczyk; unknown (mu,Vn,Vm,Vy,Um,Uy), x=1/(ik)
    import numpy as np
    A=-np.array([[complex(z) for z in row] for row in Z(acb(0),1)]); w,W=np.linalg.eig(A); i=int(np.argmax(w.real)); v=W[:,i]/(1j*float(k)*W[0,i])
    y=[acb(complex(z)) for z in [w[i]]+list(v[1:])]; x1=1/(I*k)
    def FJ(y):
        M=Z(y[0],1); vec=[x1]+y[1:]; F=[sum((M[a][b]*vec[b] for b in range(6)),acb(0)) for a in range(6)]
        return F,[[vec[a]]+[M[a][b] for b in range(1,6)] for a in range(6)]
    mid=lambda z: acb(z.real.mid(),z.imag.mid())
    for _ in range(12):
        F,J=FJ(y); d=acb_mat(J).solve(acb_mat([[z] for z in F])); y=[mid(y[a]-d[a,0]) for a in range(6)]
    rad=arb(2)**(100-ctx.prec); B=[acb(arb(z.real.mid(),rad),arb(z.imag.mid(),rad)) for z in y]; F,J=FJ(y); Y=acb_mat([[mid(z) for z in row] for row in acb_mat(J).inv().tolist()])
    _,JB=FJ(B); C=acb_mat(6,6,[1 if a==b else 0 for a in range(6) for b in range(6)])-Y*acb_mat(JB); K_=Y*acb_mat([[z] for z in F]); E=C*acb_mat([[B[a]-y[a]] for a in range(6)])
    kr=[y[a]-K_[a,0]+E[a,0] for a in range(6)]; assert all(B[a].real.contains_interior(kr[a].real) and B[a].imag.contains_interior(kr[a].imag) for a in range(6)),'Krawczyk'
    y=kr; mu=y[0]; sig,nu=mu.real,mu.imag; assert sig>0
    print('mode sigma=%s nu=%s'%(sig.str(18),nu.str(18)))
    # series: order p has harmonics j=p,p-2,..,-p ; polynomial in e^{-2 i zeta}: index m <-> j=p-2m
    v1=[x1]+y[1:]; con=lambda z: acb(z.real,-z.imag)
    S=[None,[[z/2,con(z)/2] for z in v1]]; pol={n:[None]*(P+1) for n in ('xa','ga','Hm','Hy','dm','dy')}; cc=[arb(0)]*(P+1)
    def reg(p):
        js=[p-2*m for m in range(p+1)]; m_=[p*sig+I*j*nu for j in js]; x,vn,vm,vy,um,uy_=S[p]
        c=(-eps*vn[p//2]).real if p%2==0 else arb(0); cc[p]=c; one=[acb(c) if j==0 else acb(0) for j in js]
        pol['xa'][p]=acb_poly([I*k*j*z for j,z in zip(js,x)]); pol['ga'][p]=acb_poly([o-z for o,z in zip(one,vn)])
        pol['Hm'][p]=acb_poly([m_[i]*um[i]-2*nz*uy_[i] for i in range(p+1)]); pol['Hy'][p]=acb_poly([m_[i]*uy_[i]+nz/2*um[i]+nx/2*one[i] for i in range(p+1)])
        pol['dm'][p]=acb_poly([I*k*j*z for j,z in zip(js,um)]); pol['dy'][p]=acb_poly([I*k*j*z for j,z in zip(js,uy_)])
    reg(1)
    def conv(p,lo,hi):
        R=[]
        for l in 'my':
            s=acb_poly([0])
            for q in range(lo,hi+1): s+=pol['xa'][q]*pol['H'+l][p-q]+pol['ga'][q]*pol['d'+l][p-q]
            R.append(s)
        return R
    for p in range(2,P+1):
        N=conv(p,1,p-1); cols=[[acb(0)]*(p+1) for _ in range(6)]
        for m in range(p//2+1):
            j=p-2*m; rhs=acb_mat([[acb(0)]]*4+[[-N[0][m]],[-N[1][m]]]); s=acb_mat(Z(p*sig+I*j*nu,j)).solve(rhs)
            for a_ in range(6):
                z=s[a_,0]
                if j==0: z=acb(z.real)
                cols[a_][m]=z; cols[a_][p-m]=con(z)
        S.append(cols); reg(p)
    l1=lambda pl: sum((z.abs_upper() for z in pl),arb(0))
    print('series done P=%d, coefficient rad %.1e, %.0f s'%(P,float(S[P][5][0].real.rad()),time.time()-t0))
    pw=[r1**p for p in range(2*P+1)]
    # residual orders P+1..2P (l1 norm at r1)
    Rm=Ry=arb(0)
    for p in range(P+1,2*P+1):
        N=conv(p,p-P,P); Rm+=l1(N[0].coeffs())*pw[p]; Ry+=l1(N[1].coeffs())*pw[p]
    Rm,Ry=up(Rm),up(Ry)
    # l1 norms on the strip r<=r1
    L=lambda F: up(sum((F(p)*pw[p] for p in range(1,P+1)),arb(0)))
    js=lambda p:[p-2*m for m in range(p+1)]
    wt=lambda nm,h: L(lambda p: sum((abs(h(p,j))*z.abs_upper() for j,z in zip(js(p),pol[nm][p].coeffs()+[acb(0)]*(p+1-len(pol[nm][p].coeffs())))),arb(0)))
    T=lambda p,j: p*sig+I*j*nu; one=lambda p,j: arb(1); dz=lambda p,j: arb(j)
    Sm=abs(qm)+wt('Hm',one); Sy=abs(qy)+wt('Hy',one)              # S = Ubar_t - A Ubar - f  (base value -q)
    Smz,Syz,Smt,Syt=wt('Hm',dz),wt('Hy',dz),wt('Hm',T),wt('Hy',T); gz,gt=wt('ga',dz),wt('ga',T)
    # minimum of gbar on the strip: grid in (r,zeta) with Lipschitz bounds
    gr=up(sum((arb(p)*l1(pol['ga'][p].coeffs())*r1**(p-1) for p in range(1,P+1)),arb(0)))
    def ev(nm,p_,r,z,base):   # value of base + sum_p r^p pol_p at angle z
        e=(I*z).exp(); e2=(-2*I*z).exp(); s=arb(0); rp=arb(1); ep=acb(1)
        for p in range(1,P+1): rp=rp*r; ep=ep*e; s+=rp*(ep*pol[nm][p](e2)).real
        return base+s
    save=ctx.prec; ctx.prec=80
    low={nm:[acb_poly([z for z in q.coeffs()]) if q is not None else None for q in pol[nm]] for nm in ('xa','ga')}
    def ev2(nm,r,z,base):
        e=(I*z).exp(); e2=(-2*I*z).exp(); s=arb(0); rp=arb(1); ep=acb(1)
        for p in range(1,P+1):
            rp=rp*r; ep=ep*e; b=up(rp*1)
            s+=rp*(ep*low[nm][p](e2)).real
        return base+s
    pi2=2*arb.pi(); nr,nz_=24,96; hz=pi2/nz_; hr=r1/nr; gmin=None; stack=[(r1*(2*i+1)/(2*nr),pi2*(2*j+1)/(2*nz_),hr/2,hz/2) for i in range(nr) for j in range(nz_)]; cnt=0; gfl=1e9
    for (r,z,_,_) in stack[-nz_:]: gfl=min(gfl,float(ev2('ga',r,z,g0)))
    target=arb(gfl*0.8); 
    while stack:
        r,z,a_,b_=stack.pop(); cnt+=1; lo=ev2('ga',r,z,g0)-gr*a_-gz*b_
        if lo>target: continue
        assert cnt<60000,('gmin',gfl,float(gr),float(gz),float(r),float(z),float(a_),float(b_),lo.str(5))
        if gr*a_>gz*b_: stack+=[(r-a_/2,z,a_/2,b_),(r+a_/2,z,a_/2,b_)]
        else: stack+=[(r,z-b_/2,a_,b_/2),(r,z+b_/2,a_,b_/2)]
    gm=target; gM=g0+wt('ga',one)
    print('gbar >= %s on the strip (%d cells), gbar <= %s'%(gm.str(6),cnt,gM.str(6)))
    kap=[up(s/gm) for s in (Sm,Sy)]; kz=[up(a_/gm+s*gz/gm**2) for a_,s in ((Smz,Sm),(Syz,Sy))]; kt=[up(a_/gm+s*gt/gm**2) for a_,s in ((Smt,Sm),(Syt,Sy))]
    dV=[abs(Vm0-Um0)+L(lambda p: sum(((u-w).abs_upper() for u,w in zip(S[p][2],S[p][4])),arb(0))), abs(Vy0-Uy0)+L(lambda p: sum(((u-w).abs_upper() for u,w in zip(S[p][3],S[p][5])),arb(0)))]
    bet=[up(d/gm) for d in dV]; lam=(P+1)*sig; eta=arb(1)/2; d=lam+f; et=tau/eps
    # inequality N <= M N + b ; order X,Vn,Vm,Vy,c,g,Em,Ey,Um,Uy
    n=10; M=[[arb(0)]*n for _ in range(n)]; b=[arb(0)]*n; X_,Vn,Vm,Vy,c_,g_,Em,Ey,Um,Uy=range(n)
    M[X_][Vn]=1/lam; M[Vn][Vy]=2*nx/d; M[Vn][c_]=f/d; M[Vm][Vy]=2*nz/d; M[Vm][Um]=f/d; M[Vy][Vn]=nx/2/d; M[Vy][Vm]=nz/2/d; M[Vy][Uy]=f/d
    M[c_][Vy]=eps*2*nx/(lam+(1+eps)*f); M[g_][Vn]=arb(1); M[g_][c_]=arb(1)   # c: mean value obeys <e_Vn>'=2nx<e_Vy>-(1+eps)f<e_Vn>
    M[Em][Uy]=2*nz/lam; M[Ey][Um]=nz/2/lam; M[Ey][c_]+=nx/2/lam
    for i,(E_,V_,U_,R) in enumerate(((Em,Vm,Um,Rm),(Ey,Vy,Uy,Ry))):
        M[E_][c_]+=kap[i]/lam; M[E_][X_]+=kt[i]/lam+kap[i]+et*(1+eta)*gM*k*kz[i]; M[E_][V_]+=1; M[E_][g_]+=bet[i]; b[E_]=et*(1+eta)*R; M[U_][E_]=arb(1); M[U_][X_]=kap[i]
    zz=arb_mat(n,1,[x+arb(10)**-60 for x in b]); MM=arb_mat(M); sol=[arb(0)]*n
    Mf=np.array([[float(x) for x in row] for row in M]); rho=max(abs(np.linalg.eigvals(Mf))); assert rho<1,('spectral radius',rho)
    zf=np.linalg.solve(np.eye(n)-Mf,np.array([float(x) for x in b])+1e-60*np.ones(n)+1e-3*float(max(Rm,Ry))); zt=arb_mat(n,1,[arb(float(x))*(1+arb(10)**-6) for x in zf]); chk=MM*zt
    ok=all(zt[i,0]>chk[i,0]+b[i] for i in range(n)); assert ok,'inequality'
    N=[zt[i,0] for i in range(n)]; assert N[g_]<eta*gm,'bootstrap'
    print('lambda=%.3f rho(M)=%.4f residual (%.2e,%.2e) errors: X %.2e Vn %.2e Uy %.2e g %.2e'%(float(lam),rho,float(Rm),float(Ry),float(N[X_]),float(N[Vn]),float(N[Uy]),float(N[g_])))
    # caustic at r1
    vals=[(float(ev2('xa',r1,pi2*i/720,arb(1))),i) for i in range(720)]; jm,im=min(vals)
    neg=[i for i in range(im-40,im+41) if vals[i%720][0]<0]; assert neg,('no caustic at r1',jm)
    a1,b1=pi2*neg[0]/720,pi2*neg[-1]/720
    if len(neg)<2: a1,b1=pi2*(2*im-1)/1440,pi2*(2*im+1)/1440
    ctx.prec=save
    def xb(z):
        e=(I*z).exp(); s=arb(0)
        for p in range(1,P+1): s+=pw[p]*sum((c__*e**j for j,c__ in zip(js(p),S[p][0])),acb(0)).real
        return s
    dX=(b1-a1)/k+xb(b1)-xb(a1)
    print('Jbar min at r1 = %.6f; Xbar(b)-Xbar(a)=%s for b-a=%.4f, need < -2*N_X'%(jm,dX.str(6),float(b1-a1)))
    assert dX<-2*N[X_]
    # ---- lower bracket: Jbar >= j0 on r<=r0 and |J-Jbar| <= N_J, hence no infinite density before r0
    if len(a)>6:
        r0=Q(a[6]); ctx.prec=80; xr=up(sum((arb(p)*l1(pol['xa'][p].coeffs())*r1**(p-1) for p in range(1,P+1)),arb(0))); xz=wt('xa',dz)
        rf=lambda r: min(float(ev2('xa',r,pi2*i/360,arb(1))) for i in range(360)); j0=arb(rf(r0)/3); assert j0>0,'j0'
        nr,nz_=40,90; hr,hz=r0/nr,pi2/nz_; stack=[(r0*(2*i+1)/(2*nr),pi2*(2*j+1)/(2*nz_),hr/2,hz/2) for i in range(nr) for j in range(nz_)]; cnt=0
        while stack:
            r,z,a_,b_=stack.pop(); cnt+=1
            if arb(1)-(r+a_)*xr>j0 or ev2('xa',r,z,arb(1))-xr*a_-xz*b_>j0: continue
            assert cnt<80000,'Jbar'
            if xr*a_>xz*b_: stack+=[(r-a_/2,z,a_/2,b_),(r+a_/2,z,a_/2,b_)]
            else: stack+=[(r,z-b_/2,a_,b_/2),(r,z+b_/2,a_,b_/2)]
        assert all(x<arb(10)**-12 for x in N),'pads'; pad=arb(10)**-9
        gs=gm*(1-eta); Uh=max((L(lambda p:l1(S[p][4])),L(lambda p:l1(S[p][5]))),key=float)+pad; F=max((up(2*nz*(abs(Uy0+1)+L(lambda p:l1(S[p][5])))),up((nx*abs(c0)+nz*abs(Um0)+L(lambda p:l1(S[p][4]))+L(lambda p:abs(cc[p])))/2)),key=float)+pad
        gts=gt+pad; Jm=1+wt('xa',one); Gs=wt('xa',T); NU=max((N[Um],N[Uy]),key=float); NV=max((N[Vm],N[Vy]),key=float); dv=max(dV,key=float); NF=2*NU+N[c_]; Ngt=(1+eps)*(2*N[Vy]+f*N[g_]); Ng=N[g_]
        d1=NU/gs+Uh*Ng/gs**2; dF=NF/gs+F*Ng/gs**2; d2=(NV+NU)/gs+dv*Ng/gs**2; d3=NU*gts/gs**2+Uh*Ngt/gs**2+2*Uh*gts*Ng/gs**3
        cG=2*nx/d; cJ=cG/lam                                       # N_G<=cG N_W, N_J<=cJ N_W
        al=f*Uh/gs*cJ+((2+f)+cG/2+f*F/gs*cJ+f*Uh/gs*cG+f*Uh*gts/gs**2*cJ)/lam
        be=f*Jm*d1+(f*Jm*dF+eps*f*f*d2+f*Gs*d1+f*Jm*d3+2*f*max((Rm,Ry),key=float)/gs)/lam
        assert al<1,('alpha',float(al)); NJ=cJ*be/(1-al); print('lower bracket: %d cells, Jbar>=%.2e for r<=r0, alpha=%.3f, |J-Jbar|<=%.2e'%(cnt,float(j0),float(al),float(NJ))); assert NJ<j0
    print('MB %.0f time %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,time.time()-t0))
    print('RESULT program_one eps=%s tau=%s K=(%s,%s) P=%s r1=%s: PASS r0=%s time from density amplitude 1e-3: <= %.4f'%(tuple(a[:6])+(a[6] if len(a)>6 else '-',float((r1*1000).log()/sig))))
if __name__=='__main__':
    try: main(sys.argv[1:])
    except AssertionError as e: print('RESULT program_one',*sys.argv[1:8],'FAIL',e); sys.exit(1)
