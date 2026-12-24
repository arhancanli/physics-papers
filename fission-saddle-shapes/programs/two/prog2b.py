# second half of prog2.py (executed in its name space)
A2=1; NN=polys_line=None
F1=rho2.derivative(); Nz=F1.derivative()*z1-F1*z2; Nz1=Nz.derivative()*z1-Nz*z2*3; Nz2=Nz1.derivative()*z1-Nz1*z2*4
def rg(p,c,h):
    q=p(arb_poly([c,1])).coeffs(); s=arb(0); w=arb(h)
    for u in q[1:]: s+=abs(u)*w; w*=h
    return q[0]+arb(0,U(s))
h_=arb(1)/1000; first=True
for i in range(500):   # rho^2=F(z): on z>0 F'' strictly decreasing wherever F''>=0 (then every line meets the surface at most 4 times)
    c=(2*i+1)*h_; assert rg(z1,c,h_)>0
    if rg(Nz,c,h_)<0: first=False; continue
    A2=2
    if rg(Nz1,c,h_)<0: first=False; continue
    assert first and rg(Nz2,c,h_)<0,'line count'
S1=sups([[J0[m,p][i,j] for i in range(NQ)] for m,p,nms in JOB for j in range(1) if (m,p)==(0,0)],(0,0),[MB.v['J',0,0,0]]); SJ={}
for m,p,nms in JOB:
    kd=(p,m%2); n=len(nms); j0=sups([[J0[m,p][i,j] for i in range(NQ)] for j in range(n)],kd,[MB.v['J',m,p,j] for j in range(n)]); j1=sups([[J1[m,p][i,j] for i in range(NQ)] for j in range(n)],kd,[MB.v['D',m,p,j] for j in range(n)]); SJ[m,p]=list(zip(j0,j1))
u1=ranges([TR[0,0][i,1] for i in range(NQ)],(0,0),MB.v['J',0,0,1])[1]; j=SJ[0,0][1]; assert bool(1-j[1]/(4*PI)>arb('0.5')),'jump too large'; Lam=U((u1+A2*j[0])/(1-j[1]/(4*PI))); err=lambda e: U(A2*e[0]+Lam/(4*PI)*e[1])
out('jumps: value %.1e normal derivative %.1e; double layer factor %d; Lam<=%.6f'%(max(f(a[0]) for v in SJ.values() for a in v),max(f(a[1]) for v in SJ.values() for a in v),A2,f(Lam)))
rmax=ranges([o.r for o in P],(0,1),MB.v['mu']+10)[1]; zmax=U(Z and sum(abs(q) for q in Z)); ex,ez,er=err(SJ[0,0][0]),err(SJ[0,1][0]),err(SJ[1,0][0]); ev=U((ex+rmax*er+zmax*ez)/2); edv=U(er+ez)
V_=[(TR[0,0][i,0]-o.r*TR[1,0][i,0]-o.z*TR[0,1][i,0])/2 for i,o in enumerate(P)]; DV=[-(o.nr*TR[1,0][i,0]+o.nz*TR[0,1][i,0]) for i,o in enumerate(P)]; Wn=[o.k1**2+o.k2**2-kap*DV[i] for i,o in enumerate(P)]
res=U(sups([[o.k1+o.k2+kap*V_[i]-lam for i,o in enumerate(P)]],(0,0),[MB.v['res']])[0]+kap*ev)
muS=U(ranges([o.mu for o in P],(0,0),MB.v['mu'])[1]); Us=[o.mu*Wn[i] for i,o in enumerate(P)]; supU=U(ranges(Us,(0,0),MB.v['U'])[1]+muS*kap*edv); lowU=ranges(Us,(0,0),MB.v['U'])[0]; sU2=U(ranges([u*o.s**2 for u,o in zip(Us,P)],(0,0),MB.v['Us2'])[1]+muS*kap*edv); Wr=ranges(Wn,(0,0),MB.v['W']); supW=U(big([abs(Wr[0]),abs(Wr[1])])+kap*edv)
hr=ranges([o.hc for o in P],(0,0),MB.v['hc']); hmin=hr[0]; hmax=hr[1]; ih=1/hmax   # h=b/sp ; form >= min(hmin,1/hmax) * Dirichlet form of the sphere
eh=U(big([1-hmin,hmax-1])); k1r=ranges([o.k1 for o in P],(0,0),MB.v['k1']); k2r=ranges([o.k2 for o in P],(0,0),MB.v['k2']); kk=big([abs(k1r[0]),abs(k1r[1]),abs(k2r[0]),abs(k2r[1])]); spr=ranges([o.sp for o in P],(0,0),MB.v['sp'])
def dsup(col,Mb): ms,Cf=coefs([col],(0,0)); return U(sum((abs(Cf[i,0])*ms[i] for i in range(len(ms))),arb(0))+8*NQ*alias(Mb))
kp=U(big([dsup([o.k1 for o in P],MB.v['k1']),dsup([o.k2 for o in P],MB.v['k2'])])/spr[0]); x2r=ranges([o.x2 for o in P],(0,0),MB.v['x2']); xnr=ranges([o.xn for o in P],(0,0),MB.v['xn'])
out('residual<=%.2e errors v %.1e dv %.1e | sup U %.4f sup (1-t^2)U %.4f sup|W| %.4f |h-1|<=%.1e k<=%.4f k1>=%.4f'%tuple(f(q) for q in (res,ev,edv,supU,sU2,supW,eh,kk,k1r[0])))
KU=min(150,2*K); 
def series(col,kd,Mb,extra):   # truncated series, sup error
    ms,Cf=coefs([col],kd); n=sum(1 for k in ms if k<=KU); return [(ms[i],Cf[i,0]) for i in range(n)],U(sum((abs(Cf[i,0]) for i in range(n,len(ms))),arb(0))+alias(Mb)+extra)
sUq,eU=series(Us,(0,0),MB.v['U'],muS*kap*edv); smu,em=series([o.mu for o in P],(0,0),MB.v['mu'],arb(0)); en=[o.mu*(-PI/15*o.x2*o.xn+(V_[i]*o.xn/3-o.x2*DV[i]/6)/2) for i,o in enumerate(P)]; sen,een=series(en,(0,0),MB.v['en']*2,muS*(ev*x2r[1].sqrt()/6+x2r[1]*edv/12))
PS={}
sh_,Eh_=series([o.hc for o in P],(0,0),MB.v['hc'],arb(0)); sh1,Eh1=series([o.h1 for o in P],(1,0),MB.v['h1'],arb(0)); seh,Eeh=series([o.eh for o in P],(0,0),MB.v['eh'],arb(0))   # h, dh/dt, (1-h^2)/(h(1-t^2)): the Dirichlet operator is used exactly, also for h far from 1
for m,p,nms in JOB:
    PS[m,p]=[(nm,)+series([o.mu*TR[m,p][i,j_] for i,o in enumerate(P)],(p,m%2),MB.v['S',m,p,j_],muS*err(SJ[m,p][j_])) for j_,nm in enumerate(nms) if not isinstance(nm,str)]
out('series errors: U %.1e mu %.1e energy %.1e potentials %.1e'%(f(eU),f(em),f(een),max(f(q[2]) for v in PS.values() for q in v)))
nG=2*((KU+LB+12)//2); GQ=[arb.legendre_p_root(nG,i,True) for i in range(nG//2)]; TH=[t.acos() for t,_ in GQ]; WT=[2*w for _,w in GQ]
def ev_(ser,kd): return [sum((c*((th*k).cos() if kd[1]==0 else (th*k).sin()) for k,c in ser),arb(0)) for th in TH]
Ug=ev_(sUq,(0,0)); mg=ev_(smu,(0,0)); hg=ev_(sh_,(0,0)); h1g=ev_(sh1,(1,0)); ehg=ev_(seh,(0,0)); sing=[th.sin() for th in TH]
mat=lambda rows_: arb_mat(rows_)
def gram(a,b_): return mat([[x*w for x,w in zip(r,WT)] for r in a])*mat(b_).transpose()
def spd(Q):   # LDL^T
    n=Q.nrows(); Q=[[Q[i,j] for j in range(n)] for i in range(n)]
    for k in range(n):
        if not Q[k][k]>0: return False
        for i in range(k+1,n):
            l=Q[i][k]/Q[k][k]
            for j_ in range(k+1,i+1): Q[i][j_]=Q[i][j_]-l*Q[j_][k]
            for j_ in range(k+1,i+1): Q[j_][i]=Q[i][j_]
    return True
CM={(0,0):'2.5',(0,1):'1.2',(1,0):'1.2',(1,1):'1.2',(2,0):'%.3f'%min(1.2,7*(1-f(X))),(2,1):'%.3f'%min(.9,5*(1-f(X)))}; WANT={(0,0):1,(0,1):1,(1,0):1,(1,1):1,(2,0):0,(2,1):0}; okI=True; low=Lw(small([hmin,ih]))
for (m,p),c in CM.items():
    c=arb(c); ls=list(range(m+p,LB+1,2)); n=len(ls); yy=[ylm(m,LB+1,t) for t,_ in GQ]; Y=[[yy[i][l-m]*sing[i]**m for i in range(len(TH))] for l in ls]; Uc=[a_+c*b_ for a_,b_ in zip(Ug,mg)]; dY=[[((l+1)*GQ[i][0]*yy[i][l-m]-yy[i][l+1-m]*(arb(2*l+1)/(2*l+3)*((l+1)**2-m*m)).sqrt())*sing[i]**m for i in range(len(TH))] for l in ls]; Fv=[[hg[i]*(l*(l+1))*y[i]-h1g[i]*d_[i]+m*m*ehg[i]*y[i]-Uc[i]*y[i] for i in range(len(TH))] for l,y,d_ in zip(ls,Y,dY)]; eD=2*n*((Eh_+2*Eh1)*ls[-1]*(ls[-1]+1)+Eeh*m*m)
    psi=[ev_(q[1],(p,m%2)) for q in PS[m,p]]; ns=len(psi); epsi=big([q[2] for q in PS[m,p]]); sg=[[ylm(m,max(DEN[m]),t)[q[0]-m]*sing[i]**m for i,(t,_) in enumerate(GQ)] for q in PS[m,p]]
    MS=gram(sg,psi); MS=(MS+MS.transpose())*(arb(1)/2); assert spd(MS); Mi=MS.inv(); Gm=gram(psi,Y); Cc=Mi*Gm; nrmz=gram(psi,psi); zz=sum(((Mi*nrmz*Mi.transpose())[i,i].sqrt() for i in range(ns)),arb(0)); e1=U(eU+c*em+eD+kap*arb(2).sqrt()*epsi*(2*zz+zz*zz))
    kS=kap*0 if 'noS' in sys.argv else kap; A=gram(Fv,Y)+(Gm.transpose()*Cc)*kS; Fv=(mat(Fv)+(Cc.transpose()*mat(psi))*kS); Fv=[[Fv[i,q] for q in range(len(TH))] for i in range(n)]; FY=gram(Fv,Y); T2=gram(Fv,Fv)-FY*FY.transpose(); L1=ls[-1]+2; beta=Lw(low*L1*(L1+1)-supU-c*muS-e1); assert beta>0
    Q=A-T2*(1/beta); Q=mat([[(Q[i,j_]+Q[j_,i])/2+(-e1 if i==j_ else 0) for j_ in range(n)] for i in range(n)]); w_,vv=np.linalg.eigh(np.array([[f(Q[i,j_]) for j_ in range(n)] for i in range(n)])); neg=int((w_<=0).sum())
    if neg: H=mat([[arb(float(vv[i,j_])) for j_ in range(neg)] for i in range(n)]); Q=Q+(H*H.transpose())*77
    ok=spd(Q); okI=okI and ok and neg<=WANT[m,p]; out('m=%d parity %d: >= %s mass outside dimension %d: %s  lowest %s e1 %.1e'%(m,p,c.str(2),neg,ok,np.round(w_[:3],3),f(e1)))
    if (m,p)==(0,0):
        ns=len(sg); li=[q[0] for q in PS[0,0]]; ds=[[(l+1)*t*yy[i][l]-yy[i][l+1]*(arb(2*l+1)/(2*l+3)).sqrt()*(l+1) for i,(t,_) in enumerate(GQ)] for l in li]; H=gram([[hg[i]*d_[i]/sing[i]**2 for i in range(len(TH))] for d_ in ds],ds)-gram([[a_*b_ for a_,b_ in zip(s_,Ug)] for s_ in sg],sg)+MS*kap; MM=gram([[a_*b_ for a_,b_ in zip(s_,mg)] for s_ in sg],sg); me=gram([mg],sg)
        n_=lambda Q_: np.array([[f(Q_[i,j_]) for j_ in range(Q_.ncols())] for i in range(Q_.nrows())]); Zn=sl.null_space(n_(me)); e_,v_=sl.eigh(Zn.T@n_(H)@Zn,Zn.T@n_(MM)@Zn); ze=Zn@v_[:,0]; ze=[arb(float(q)) for q in ze]; ze[0]-=(sum((me[0,i]*ze[i] for i in range(ns)),arb(0))/me[0,0]).mid(); zv=mat([[q] for q in ze]); n1=sum((abs(q) for q in ze),arb(0)); n2=sum((q*q for q in ze),arb(0)); rest=U(abs((me*zv)[0,0])+em*(2*n2).sqrt())
        qz=(zv.transpose()*H*zv)[0,0]+(eU+Eh_*li[-1]*(li[-1]+1))*n2+kap*arb(2).sqrt()*n1**2*epsi; mz=(zv.transpose()*MM*zv)[0,0]; mlo,mhi=Lw(mz-em*n2),U(mz+em*n2)
tests=[]   # m>=3: low*[(1-q) m(m+1)+q m^2/(1-t^2)] - U > c3 mu, multiplied by 1-t^2, for one q
for q10 in (10,8,6,4,2,0):
    q=arb(q10)/10; col=[o.r**2*(Wn[i]+arb('0.2'))-o.hc*o.s**2*low*(1-q)*12-9*q for i,o in enumerate(P)]; tests.append((q10/10,f(ranges(col,(0,0),MB.v['r2W'])[1]+rmax**2*kap*edv)))   # multiplied by h(1-t^2)
ok3=any(v<-1e-6 for _,v in tests); out('m>=3:',ok3,min(tests,key=lambda v:v[1]))

area=2*PI*(sum((c*2/(1-arb(k)**2) for k,c in smu),arb(0))+arb(0,U(2*em))); DD=2*PI*(sum((c*2/(1-arb(k)**2) for k,c in sen),arb(0))+arb(0,U(2*een))); ar=Lw(area).sqrt()
vol=PI*sum((WT[i]*rho2(t)*z1(t) for i,(t,_) in enumerate(GQ)),arb(0)); assert 3*K+4<2*nG; dV=U(abs(vol-4*PI/3)); w1=U(supW+2*kk*res+kap*Lam); cons=rest*2*PI/Lw(area); mu1=Lw(-(qz+(2*w1*mlo.sqrt()*cons+w1*cons**2)*10)/mhi)
out('trial Q/mass <= %.5f, volume defect %.1e'%(-f(mu1),f(dV)))
# Newton-Kantorovich with the constants of the paper, evaluated with 5 to 10 per cent more room
C0=U(1/(small([mu1,arb(CM[0,0])])-2*kk*res)); om=arb(25); a1=U(big([C0,(C0*w1+1)/ar/om])); a7=(w1*a1+1)/ar; a3=1+w1*a1; a2=(a1*a3).sqrt(); Kneg=U(big([arb(0),-(k1r[0]*k2r[1])])); a4=(a3**2+Kneg*a2**2).sqrt(); a6=(a4*(a4**2+(kk*a2)**2).sqrt()/PI).sqrt(); Lh=U(spr[1]*PI/2); a5=a1/ar+a6*Lh
ca=PI/2*x2r[1]/xnr[0]/x2r[0].sqrt(); gv=arb('12.8')
def theta(r):
    e5,e6=a5*r,a6*r; assert kk*e5<0.01 and e6<0.01 and e5<0.01; Li=ca*(e6+kk*e5); assert Li<0.05; il=Li/(1-Li); q=kk*e5
    t=5*kk**2*e6**2*a1+((2.2*kk*a3+2.7*kp*a2+9*kk*q/kk*a2+9*kk**2*e6*a2)*r+9*kk*e6**2*a4*r)*a5+(2.4*q+1.8*e6**2)*a3+(3.5*kp*a1+4.4*kk*a2+3.5*e6*a4)*r*a6
    t+=kap*a1*(2.2*kk*q*2*PI+2.2*kk*(gv+1.2*Lam)*e5+2.2*q*gv+Lam*(3.4*(q+e6)+1.2*il)+Lam*(4.8*q+1.3*il))
    t+=(abs(lam)+a7*r)*2.2*kk*q*a1+2.2*kk*a7*r*a1+2.2*q*a7*U(area).sqrt()+om*2.2*q*a1*U(area).sqrt(); return U(t)
r0=U(res*U(area).sqrt()+om*dV); r=U(2*r0); th=theta(r); okN=bool(r0+th*r<r and th<1)
dl=kk*a5*r+a6*r; Li=ca*dl; il=Li/(1-Li); dH=a7*r+kap*(gv+1.2*Lam)*a5*r+res; assert bool(xnr[0]>0) and bool(C0>0); mr=U((rmax/point(PI/2).r)**2); d2=arb('1.1')*(mr-arb('0.5'))*dH+6*mr*kp*Lh*dl; d1=dH+d2; dW=2.2*kk*(d1+d2)+(d1+d2)**2+kap*(2.2*dl*gv+Lam*(3.4*dl+1.2*il)); loss=U(dW+14*dl*w1+kap*Lam*(3.5*il+11*dl)+12*dl); okT=bool(loss<0.1 and mu1>3*loss)
out('NK: C0 %.3f |F(0)| %.2e r %.2e theta %.2e -> %s; index transfer loss %.2e (rho ratio squared %.5f, min x.nu %.4f) -> %s'%(f(C0),f(r0),f(r),f(th),okN,f(loss),f(mr),f(xnr[0]),okT))
BB=(area+kap*DD)/(4*PI)-1-2*X; BB=BB+arb(0,U((2*r0+4*(a3+w1*a1+a7*ar+1)*r)*a1*r+abs(lam)*dV)); out('RESULT2 x=%s %s surface/4pi %s D_h %s B in %s'%(d['x'],'OK' if okI and ok3 and okN and okT else 'FAIL',(area/(4*PI)).str(10),DD.str(10),BB.str(9)))
