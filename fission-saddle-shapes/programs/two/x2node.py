# Program 2 for whole intervals of x, stage 1 (no import from program 1): one node surface. Methods of prog2.py: functions of theta (t=cos theta), parametric curvature formulas, Q_n by descending ratios,
# sup norms through the cosine series on 4NQ equispaced points plus a bound on the strip |Im theta|<=a (aliasing); other focal length, degree and densities than program 1. Small memory: point by point.
# usage: x2node.py SHAPE.json OUT.pkl [cf M NQ a NF]   -> cosine series (coefficients, total errors) of U, mu, energy density, h, h', (1-h^2)/(h sin^2), S[1], mu S[s_k]; residual; Lam
import sys,json,math,time,os,pickle,resource
import numpy as np
from flint import arb,acb,arb_mat,acb_poly,arb_poly,ctx
ctx.prec=300; PI=arb.pi(); t00=time.time(); f=lambda a: float(a.mid())
RSS=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
def out(*a):
    print(*a,'[%.0f s, %.0f MB]'%(time.time()-t00,RSS()),flush=True)
    if float(os.environ.get('MEMMAX','0')) and RSS()>float(os.environ['MEMMAX']): print('MEMORY LIMIT'); sys.exit(9)
def U(a): return arb(a.upper()) if isinstance(a,arb) else arb(abs(a).upper())
def Lw(a): return arb(a.lower())
def big(l):
    m=None
    for a in l:
        a=U(a)
        if m is None or a>m: m=a
    return m
def small(l):
    m=None
    for a in l:
        a=Lw(a)
        if m is None or a<m: m=a
    return m
d=json.load(open(sys.argv[1])); dy=lambda v: arb(int(v[0]))*arb(2)**int(v[1]); B=[dy(v) for v in d['b']]; Z=[dy(v) for v in d['z']]; lam=dy(d['lam']); X=dy(d['x']); kap=15*X/(2*PI); K=len(B)-1; arg=lambda i,v: float(sys.argv[i]) if len(sys.argv)>i else v
C=arb(str(round(arg(3,1.18)/1.1*d['c'],3))); M=int(arg(4,d['M']+4)); NQ=int(arg(5,max(180,5*M))); a_=arg(6,0.13); NF=int(arg(7,1.6*M))
DEN={0:[0,1,2,3,4,5,6,7],1:[1,2,3,4,5,6],2:[2,3,4]}
def legs(n,t):
    p=[t*0+1,t]
    for k in range(1,n): p.append((t*p[k]*(2*k+1)-p[k-1]*k)/(k+1))
    return p
class Pt: pass
def point(th):   # real theta in (0,pi/2]; geometry by parametric formulas
    o=Pt(); c=th.cos(); s=th.sin(); p=legs(K,c); s2=s*s
    dp=[c*0]+[(p[l-1]-c*p[l])*l/s2 for l in range(1,K+1)]; ddp=[(2*c*dp[l]-p[l]*(l*(l+1)))/s2 for l in range(K+1)]
    e=lambda q,co: sum((co[l]*q[l] for l in range(K+1) if co[l]!=0),arb(0)); b,b1,b2=e(p,B),e(dp,B),e(ddp,B); z,z1,z2=e(p,Z),e(dp,Z),e(ddp,Z)
    r=b*s; bt=-b1*s; btt=b2*s2-b1*c; rt=bt*s+b*c; rtt=btt*s+2*bt*c-b*s; zt=-z1*s; ztt=z2*s2-z1*c; sp=(rt*rt+zt*zt).sqrt()
    o.th=th;o.s=s;o.c=c;o.r=r;o.z=z;o.nr=-zt/sp;o.nz=rt/sp;o.k1=(rtt*zt-ztt*rt)/sp**3;o.k2=o.nr/r;o.mu=r*sp/s;o.xn=r*o.nr+z*o.nz;o.x2=r*r+z*z;o.sp=sp;o.hc=r/(s*sp); o.h1=-(rt/(s*sp)-r*c/(s2*sp)-r*(rt*rtt+zt*ztt)/(s*sp**3))/s; o.eh=(1-o.hc**2)/(o.hc*s2)
    Ra=(r*r+(z+C)**2).sqrt(); Rb=(r*r+(z-C)**2).sqrt(); o.xi=(Ra+Rb)/(2*C); o.et=(Ra-Rb)/(2*C); da=(r*o.nr+(z+C)*o.nz)/Ra; db=(r*o.nr+(z-C)*o.nz)/Rb; o.dx=(da+db)/(2*C); o.de=(da-db)/(2*C); return o
def pfam(m,x):   # m-th derivative of P_n, and its derivative
    v=arb(1)
    for k in range(1,m+1): v*=2*k-1
    p={m-1:arb(0),m:v}
    for n in range(m,M): p[n+1]=(p[n]*x*(2*n+1)-p[n-1]*(n+m))/(n-m+1)
    w=x*x-1; return p,{n:((n-m)*x*p[n]-(n+m)*p[n-1])/w for n in range(m,M+1)}
def qfam(m,x):   # real x>1; m-th derivative of Q_n by descending ratios started from a proved ball
    n0=M+161; r=(x-(x*x-1).sqrt())*arb(n0+m)/n0; r=arb(r/2)+arb(0,U(r/2)); R={}   # 0 <= q_n/q_{n-1} <= (n+m)/n (x-sqrt(x^2-1)), from q_n = c_n int (1-u^2)^n/(x-u)^(n+m+1) du
    for n in range(M+160,m-1,-1):
        r=arb(n+m)/((2*n+1)*x-(n-m+1)*r)
        if n<=M: R[n]=r
    q0=((x+1)/(x-1)).log()/2; w=1/(x*x-1); d1=-w; d2=2*x*w*w
    top={0:q0,1:q0+x*d1,2:3*q0+6*x*d1+(3*x*x-1)/2*d2}[m]; q={m:top}
    if m: q[m-1]=top/R[m]
    for n in range(m+1,M+1): q[n]=q[n-1]*R[n]
    dq={}
    for n in range(m,M+1): dq[n]=-w if (n==0) else ((n-m)*x*q[n]-(n+m)*q[n-1])*w
    return q,dq
def rows(o,m):
    p,dp=pfam(m,o.xi); e,de=pfam(m,o.et); q,dq=qfam(m,o.xi); rm=o.r**m; dr=m*o.r**(m-1)*o.nr if m else arb(0); I=[];dI=[];E=[];dE=[]
    for n in range(m,M+1):
        I.append(rm*p[n]*e[n]); E.append(rm*q[n]*e[n]); dI.append(dr*p[n]*e[n]+rm*(dp[n]*e[n]*o.dx+p[n]*de[n]*o.de)); dE.append(dr*q[n]*e[n]+rm*(dq[n]*e[n]*o.dx+q[n]*de[n]*o.de))
    return I,dI,E,dE
def ylm(m,lmax,t):   # orthonormal associated Legendre functions without the factor sin^m
    c=arb(1)
    for k in range(1,m+1): c*=arb(2*k+1)/(2*k)
    y=[(c/2).sqrt()]; y.append(t*y[0]*arb(2*m+3).sqrt())
    for l in range(m+2,lmax+1): y.append((t*y[-1]-y[-2]*(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt())*(arb(4*l*l-1)/(l*l-m*m)).sqrt())
    return y
JOB=[(0,0,['xn','one']+[l for l in DEN[0] if l%2==0]),(0,1,['nz']+[l for l in DEN[0] if l%2]),(1,0,['nr']+[l for l in DEN[1] if l%2]),(1,1,[l for l in DEN[1] if l%2==0]),(2,0,[l for l in DEN[2] if l%2==0]),(2,1,[l for l in DEN[2] if l%2])]
def dens(o,m,nm):
    if nm=='one': return arb(1)
    if isinstance(nm,str): return getattr(o,nm)
    return ylm(m,max(DEN[m]),o.c)[nm-m]*o.s**m
fp=[point(PI*(2*i+1)/(4*NF)) for i in range(NF)]; FIT={}; SC={}
for m in (0,1,2):   # least squares, normal equations summed point by point
    n=M-m+1; mI=mE=None
    for o in fp[::max(1,NF//24)]:
        R=rows(o,m); a=[abs(v).mid() for v in R[0]]; e=[abs(v).mid() for v in R[2]]; mI=a if mI is None else [max(p,q) for p,q in zip(mI,a)]; mE=e if mE is None else [max(p,q) for p,q in zip(mE,e)]
    SC[m]=([(1/v).mid() for v in mI],[(1/v).mid() for v in mE]); sI,sE=SC[m]; J_=[j for j in JOB if j[0]==m]; KS=[[k for k in range(n) if k%2==p] for _,p,_ in J_]; NE=[arb_mat(2*len(k),2*len(k)) for k in KS]; RH=[arb_mat(2*len(k),len(j[2])) for k,j in zip(KS,J_)]
    for o in fp:
        R=rows(o,m); ss=o.s.sqrt()
        for q,(ks,j) in enumerate(zip(KS,J_)): a=arb_mat([[(R[wh][k]*sI[k]*ss).mid() for k in ks]+[(-R[2+wh][k]*sE[k]*ss).mid() for k in ks] for wh in (0,1)]); at=a.transpose(); NE[q]=(NE[q]+at*a).mid(); RH[q]=(RH[q]+at*arb_mat([[0]*len(j[2]),[(4*PI*dens(o,m,nm)*ss).mid() for nm in j[2]]])).mid()
    for q,(ks,j) in enumerate(zip(KS,J_)): FIT[m,j[1]]=(ks,NE[q].solve(RH[q],algorithm='approx').mid())
del fp
out('c %.3f M %d NQ %d; fits done; largest coefficient %.1e'%(f(C),M,NQ,max(abs(f(W[i,j])) for _,W in FIT.values() for i in range(W.nrows()) for j in range(W.ncols()))))
P=[point(PI*(2*j+1)/(4*NQ)) for j in range(NQ)]; TR={};J0={};J1={}
for m in (0,1,2):
    sI,sE=SC[m]; J_=[j for j in JOB if j[0]==m]; WW=[]
    for j in J_: ks,W=FIT[m,j[1]]; h=len(ks); nj=len(j[2]); WW.append((ks,arb_mat([[W[i,q] for q in range(nj)] for i in range(h)]),arb_mat([[W[h+i,q] for q in range(nj)] for i in range(h)]),nj)); TR[m,j[1]]=[];J0[m,j[1]]=[];J1[m,j[1]]=[]
    for o in P:
        R=rows(o,m)
        for j,(ks,wI,wE,nj) in zip(J_,WW):
            I=arb_mat([[R[0][k]*sI[k] for k in ks],[R[1][k]*sI[k] for k in ks]])*wI; E=arb_mat([[R[2][k]*sE[k] for k in ks],[R[3][k]*sE[k] for k in ks]])*wE; p=j[1]
            TR[m,p].append([I[0,q] for q in range(nj)]); J0[m,p].append([I[0,q]-E[0,q] for q in range(nj)]); J1[m,p].append([E[1,q]-I[1,q]+4*PI*dens(o,m,nm) for q,nm in enumerate(j[2])])
out('values at %d points'%NQ)
def mono(c):
    p0,p1=arb_poly([1]),arb_poly([0,1]); s=p0*c[0]+p1*c[1]; x=arb_poly([0,1])
    for n in range(1,len(c)-1): p0,p1=p1,(x*p1*(2*n+1)-p0*n)*(1/arb(n+1)); s+=p1*c[n+1]
    return s
b,z=mono(B),mono(Z); T=arb_poly([0,1]); s2=arb_poly([1,0,-1]); b1,z1=b.derivative(),z.derivative(); b2,z2=b1.derivative(),z1.derivative(); rho2=s2*b*b; Ct=arb_poly([C]); nzs=T*b-s2*b1
polys=dict(b=b,z=z,z1=z1,nzs=nzs,sp2=nzs*nzs+s2*z1*z1,Ra=rho2+(z+Ct)*(z+Ct),Rb=rho2+(z-Ct)*(z-Ct),xns=s2*b*z1+z*nzs,na=s2*b*z1+(z+Ct)*nzs,nb=s2*b*z1+(z-Ct)*nzs,k1n=z1*(s2*(b+T*b1*3-s2*b2)+T*nzs)-nzs*s2*z2,x2=rho2+z*z,s2=s2,pe=z1*z1-b*b-T*b*b1*2+s2*b1*b1); polys['nh1']=b1*polys['sp2']-b*polys['sp2'].derivative()*(arb(1)/2)
vI=(rho2*z1).integral(); dV=U(abs(PI*(vI(arb(1))-vI(arb(-1)))-4*PI/3)); polys={k:acb_poly([acb(c) for c in p.coeffs()]) for k,p in polys.items()}
def shift(p,c,r):
    q=p(acb_poly([c,1])).coeffs(); s=arb(0); w=arb(r)
    for a in q[1:]: s+=abs(a)*w; w*=r
    return q[0],U(s)
def root(c,r):
    if not Lw(c.real)-r>0: raise ZeroDivisionError
    m=c.sqrt(); e=U(r/m.real); return m,e
def absup(c,r): return U(abs(c)+r)
def absin(c,r): return Lw(abs(c)-r)
MBv={}
def MBadd(k,v): v=U(v); MBv[k]=v if k not in MBv or v>MBv[k] else MBv[k]
def ylm_abs(m,x): return [abs(a) for a in ylm(m,max(DEN[m]),x)]
def ball(c,r):   # t in disc(c,r): bounds of all functions used
    q={k:shift(p,c,r) for k,p in polys.items()}; sp,spr=root(*q['sp2']); Ra,Rar=root(*q['Ra']); Rb,Rbr=root(*q['Rb']); isp=1/absin(sp,spr); iRa=1/absin(Ra,Rar); iRb=1/absin(Rb,Rbr); A=lambda k: absup(*q[k]); ib=1/absin(*q['b'])
    xc,xr=(Ra+Rb)/(2*C),(Rar+Rbr)/(2*C); ec,er=(Ra-Rb)/(2*C),(Rar+Rbr)/(2*C); lo=Lw(xc.real)-xr
    if not lo>1: raise ZeroDivisionError
    Xx=U((abs(xc-1)+abs(xc+1))/2+xr); Xe=U((abs(ec-1)+abs(ec+1))/2+er); sn=U((absup(*q['s2'])).sqrt()); rr=sn*A('b'); nr=sn*A('z1')*isp; nz=A('nzs')*isp; dx=(A('na')*isp*iRa+A('nb')*isp*iRb)/(2*C); de=dx; o={}
    o['k1']=A('k1n')*isp**3; o['k2']=A('z1')*isp*ib; o['nr']=nr; o['nz']=nz; o['xn']=A('xns')*isp; o['one']=arb(1); o['mu']=A('b')*U(abs(sp)+spr); o['x2']=A('x2'); o['z']=A('z'); Tt=U((abs(c-1)+abs(c+1))/2+r)
    for m in (0,1,2):
        px,pe=pfam(m,Xx)[0],pfam(m,Xe)[0]; px1,pe1=pfam(m+1,Xx)[0],pfam(m+1,Xe)[0]; qq,dqq=qfam(m,lo); sI,sE=SC[m]; rm=rr**m; dr=m*rr**(m-1)*nr if m else arb(0); y=ylm_abs(m,Tt)
        for mm,p,nms in JOB:
            if mm!=m: continue
            ks,W=FIT[m,p]; h=len(ks); tI=[];tE=[];uI=[];uE=[]
            for k in ks:
                n=m+k; a1=px1[n] if n>m else arb(0); a2=pe1[n] if n>m else arb(0); Q0=abs(qq[n]); Q1=abs(dqq[n])
                tI.append(U(rm*px[n]*pe[n]*sI[k])); tE.append(U(rm*Q0*pe[n]*sE[k])); uI.append(U((dr*px[n]*pe[n]+rm*(a1*pe[n]*dx+px[n]*a2*de))*sI[k])); uE.append(U((dr*Q0*pe[n]+rm*(Q1*pe[n]*dx+Q0*a2*de))*sE[k]))
            for j,nm in enumerate(nms):
                I=sum((abs(W[i,j])*tI[i] for i in range(h)),arb(0)); E=sum((abs(W[h+i,j])*tE[i] for i in range(h)),arb(0)); dI=sum((abs(W[i,j])*uI[i] for i in range(h)),arb(0)); dE=sum((abs(W[h+i,j])*uE[i] for i in range(h)),arb(0)); den=o[nm] if isinstance(nm,str) else y[nm-m]*sn**m
                MBadd(('J',m,p,j),I+E); MBadd(('D',m,p,j),dI+dE+4*PI*den); o['T',m,p,j]=I
    v=(o['T',0,0,0]+rr*o['T',1,0,0]+o['z']*o['T',0,1,0])/2; dv=nr*o['T',1,0,0]+nz*o['T',0,1,0]; W_=o['k1']**2+o['k2']**2+kap*dv
    for k,v_ in dict(res=o['k1']+o['k2']+kap*v+abs(lam),U=o['mu']*W_,mu=o['mu'],en=2*o['mu']*(o['x2']*o['xn']/4+(v*o['xn']/3+o['x2']*dv/6)/2),h=A('b')*isp,h1=A('nh1')*isp**3,eh=A('pe')*isp*ib,r=rr,x2=o['x2'],z=A('z')).items(): MBadd(k,v_)
    for m,p,nms in JOB:
        for j,nm in enumerate(nms): MBadd(('S',m,p,j),o['mu']*o['T',m,p,j])
def strip(a):
    stack=[(i*math.pi/2/24,(i+1)*math.pi/2/24,0.,a) for i in range(24)]; cnt=0
    while stack:
        u0,u1,v0,v1=stack.pop(); cu,cv=(u0+u1)/2,(v0+v1)/2; hr=math.hypot(u1-u0,v1-v0)/2*1.0000001; th=acb(cu,cv); c=th.cos(); r=U(abs(th.sin())*hr+(arb(cv+hr).cosh())*hr*hr); ok=hr<0.017
        if ok:
            try: ball(c,r); cnt+=1
            except ZeroDivisionError: ok=False
        if not ok:
            if hr<1e-5: raise RuntimeError('strip')
            stack+=[(u0,cu,v0,cv),(cu,u1,v0,cv),(u0,cu,cv,v1),(cu,u1,cv,v1)]
    return cnt
nb=strip(a_); a=arb(a_); out('strip a=%g covered by %d balls; bounds: J %.1e D %.1e res %.1e U %.1e'%(a_,nb,max(f(MBv[k]) for k in MBv if k[0]=='J'),max(f(MBv[k]) for k in MBv if k[0]=='D'),f(MBv['res']),f(MBv['U'])))
alias=lambda Mb: U(Mb*8*(-a*2*NQ+a).exp()/(1-(-a).exp()))   # |f-I_N f| and coefficient aliasing, N=4 NQ points
CTAB=[(PI*i/(4*NQ)).cos() for i in range(8*NQ)]; NB=24
def coefs(cols,kind):   # kind: (parity in t, power of sin mod 2). list of value columns -> modes and coefficients ; the cosines come from one table, blocks of NB modes
    p,q=kind; ms=[k for k in range(0 if q==0 else 1,2*NQ) if k%2==(p if q==0 else 1-p)][:NQ]; V=arb_mat([[c[i] for c in cols] for i in range(NQ)]); o=[]
    for s in range(0,len(ms),NB):
        A=arb_mat([[CTAB[(2*i+1)*k%(8*NQ)] if q==0 else CTAB[((2*i+1)*k-2*NQ)%(8*NQ)] for i in range(NQ)] for k in ms[s:s+NB]])*V
        for r_,k in enumerate(ms[s:s+NB]): w=(arb(2) if k else arb(1))/NQ; o.append([A[r_,j]*w for j in range(len(cols))])
    return ms,o
def sups(cols,kind,Ms): ms,Cf=coefs(cols,kind); return [U(sum((abs(c[j]) for c in Cf),arb(0))+alias(Ms[j])) for j in range(len(cols))]
def rmaxi(col,kind,Mb): ms,Cf=coefs([col],kind); d1=sum((abs(c[0])*k for c,k in zip(Cf,ms)),arb(0)); return U(big(col)+d1*PI/(4*NQ)+alias(Mb))
SJ={}
for m,p,nms in JOB:
    kd=(p,m%2); n=len(nms); cc=sups([[J0[m,p][i][j] for i in range(NQ)] for j in range(n)]+[[J1[m,p][i][j] for i in range(NQ)] for j in range(n)],kd,[MBv['J',m,p,j] for j in range(n)]+[MBv['D',m,p,j] for j in range(n)]); SJ[m,p]=list(zip(cc[:n],cc[n:]))
A2=2; u1=rmaxi([TR[0,0][i][1] for i in range(NQ)],(0,0),MBv['J',0,0,1]); j=SJ[0,0][1]; assert bool(1-j[1]/(4*PI)>arb('0.5')),'jump too large'; Lam=U((u1+A2*j[0])/(1-j[1]/(4*PI))); err=lambda e: U(A2*e[0]+Lam/(4*PI)*e[1])
out('jumps: value %.1e normal derivative %.1e; Lam<=%.6f'%(max(f(a[0]) for v in SJ.values() for a in v),max(f(a[1]) for v in SJ.values() for a in v),f(Lam)))
rmax=rmaxi([o.r for o in P],(0,1),MBv['r']); zmax=rmaxi([o.z for o in P],(1,0),MBv['z']); ex,ez,er=err(SJ[0,0][0]),err(SJ[0,1][0]),err(SJ[1,0][0]); ev=U((ex+rmax*er+zmax*ez)/2); edv=U(er+ez)
V_=[(TR[0,0][i][0]-o.r*TR[1,0][i][0]-o.z*TR[0,1][i][0])/2 for i,o in enumerate(P)]; DV=[-(o.nr*TR[1,0][i][0]+o.nz*TR[0,1][i][0]) for i,o in enumerate(P)]; Wn=[o.k1**2+o.k2**2-kap*DV[i] for i,o in enumerate(P)]
res=U(sups([[o.k1+o.k2+kap*V_[i]-lam for i,o in enumerate(P)]],(0,0),[MBv['res']])[0]+kap*ev); muS=rmaxi([o.mu for o in P],(0,0),MBv['mu']); x2S=rmaxi([o.x2 for o in P],(0,0),MBv['x2']); KU=min(150,2*K+16); MX=lambda a: [str(v) for v in a.mid().man_exp()]
def series(cols,kd,Mb,extra):   # truncated series (centres of the balls), total sup error against the TRUE functions
    ms,Cf=coefs(cols,kd); n=sum(1 for k in ms if k<=KU); return [(kd,[(ms[i],MX(Cf[i][j])) for i in range(n)],f(U(sum((abs(Cf[i][j]) for i in range(n,len(ms))),arb(0))+sum((Cf[i][j].rad() for i in range(n)),arb(0))+alias(Mb[j])+extra[j]))*(1+1e-12)) for j in range(len(cols))]
en=[o.mu*(-PI/15*o.x2*o.xn+(V_[i]*o.xn/3-o.x2*DV[i]/6)/2) for i,o in enumerate(P)]; z0=arb(0); S={}
S['U'],S['mu'],S['en'],S['h'],S['eh'],S['S1']=series([[o.mu*Wn[i] for i,o in enumerate(P)],[o.mu for o in P],en,[o.hc for o in P],[o.eh for o in P],[TR[0,0][i][1] for i in range(NQ)]],(0,0),[MBv[k] for k in ('U','mu','en','h','eh')]+[MBv['J',0,0,1]],[muS*kap*edv,z0,muS*(ev*x2S.sqrt()/6+x2S*edv/12),z0,z0,err(SJ[0,0][1])])
S['h1'],=series([[o.h1 for o in P]],(1,0),[MBv['h1']],[z0])
for m,p,nms in JOB:
    js=[j for j,nm in enumerate(nms) if not isinstance(nm,str)]
    for j,s_ in zip(js,series([[o.mu*TR[m,p][i][j] for i,o in enumerate(P)] for j in js],(p,m%2),[MBv['S',m,p,j] for j in js],[muS*err(SJ[m,p][j]) for j in js])): S[m,p,nms[j]]=s_
pickle.dump(dict(name=os.path.basename(sys.argv[1])[:-5],x=d['x'],b=d['b'],z=d['z'],lam=d['lam'],K=K,res=f(res)*(1+1e-12),Lam=f(Lam)*(1+1e-12),edv=f(edv)*(1+1e-12),dV=f(dV)*(1+1e-12)+1e-300,S=S),open(sys.argv[2],'wb'))
out('total errors',{str(k):'%.0e'%v[2] for k,v in S.items()}); print('RESULT node2 %s x=%.9f residual <= %.2e OK, memory %.0f MB'%(os.path.basename(sys.argv[1])[:-5],f(X),f(res),RSS()),flush=True)
