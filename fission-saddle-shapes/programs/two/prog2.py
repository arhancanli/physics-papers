# Second program, no import from the first. Same stored shape and the same text; other methods:
#  functions of theta (t=cos theta), curvatures from the parametric formulas, Q_n by the descending ratio recursion (interval contraction),
#  sup norms by the cosine series on N equispaced points plus a bound on a complex strip |Im theta|<=a (aliasing), other focal length, degree, blocks, densities.
import sys,json,math,time
import numpy as np, scipy.linalg as sl
from flint import arb,acb,arb_mat,acb_poly,arb_poly,ctx
ctx.prec=330; PI=arb.pi(); t00=time.time(); f=lambda a: float(a.mid())
def out(*a): print(*a,'[%.0f s]'%(time.time()-t00),flush=True)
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
d=json.load(open(sys.argv[1])); dy=lambda v: arb(int(v[0]))*arb(2)**int(v[1]); B=[dy(v) for v in d['b']]; Z=[dy(v) for v in d['z']]; lam=dy(d['lam']); X=arb(([q[3:] for q in sys.argv if q.startswith('x0=')] or [repr(d['x'])])[0]); kap=15*X/(2*PI); K=len(B)-1
C=arb(sys.argv[2] if len(sys.argv)>2 else '1.0'); M=int(sys.argv[3]) if len(sys.argv)>3 else 78; NQ=int(sys.argv[4]) if len(sys.argv)>4 else 440; a_=float(sys.argv[5]) if len(sys.argv)>5 else 0.11; NF=int(sys.argv[6]) if len(sys.argv)>6 else 130; LB=int(sys.argv[7]) if len(sys.argv)>7 else 40
DEN={0:[0,1,2,3,4,5,6,7],1:[1,2,3,4,5,6],2:[2,3,4]}
def legs(n,t):   # P_0..P_n at t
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
# ---- densities per (m, parity of the function in t without sin^m)
JOB=[(0,0,['xn','one']+[l for l in DEN[0] if l%2==0]),(0,1,['nz']+[l for l in DEN[0] if l%2]),(1,0,['nr']+[l for l in DEN[1] if l%2]),(1,1,[l for l in DEN[1] if l%2==0]),(2,0,[l for l in DEN[2] if l%2==0]),(2,1,[l for l in DEN[2] if l%2])]
def dens(o,m,nm):
    if nm=='one': return arb(1)
    if isinstance(nm,str): return getattr(o,nm)
    return ylm(m,max(DEN[m]),o.c)[nm-m]*o.s**m
fp=[point(PI*(2*i+1)/(4*NF)) for i in range(NF)]; FIT={}; SC={}
RW={}
for m in (0,1,2):
    RW[m]=[rows(o,m) for o in fp]; n=M-m+1
    SC[m]=([1/arb(big([abs(R[0][k]) for R in RW[m]]).mid()) for k in range(n)],[1/arb(big([abs(R[2][k]) for R in RW[m]]).mid()) for k in range(n)]); SC[m]=tuple([a.mid() for a in S] for S in SC[m])
for m,p,nms in JOB:
    ks=[k for k in range(M-m+1) if k%2==p]; sI,sE=SC[m]; A=[]
    for wh in (0,1):
        for i,o in enumerate(fp): A.append([(RW[m][i][wh][k]*sI[k]*o.s.sqrt()).mid() for k in ks]+[(-RW[m][i][2+wh][k]*sE[k]*o.s.sqrt()).mid() for k in ks])
    A=arb_mat(A); rhs=arb_mat([[0]*len(nms)]*NF+[[(4*PI*dens(o,m,nm)*o.s.sqrt()).mid() for nm in nms] for o in fp]); N=(A.transpose()*A).mid(); FIT[m,p]=(ks,N.solve((A.transpose()*rhs).mid(),algorithm='approx').mid())
out('fits done; largest coefficient %.1e'%max(abs(f(W[i,j])) for _,W in FIT.values() for i in range(W.nrows()) for j in range(W.ncols())))
# ---- values on the equispaced points theta_j=(j+1/2) pi/(2 NQ), j<NQ (quarter; N=4NQ points on the circle)
P=[point(PI*(2*j+1)/(4*NQ)) for j in range(NQ)]; TR={}; J0={}; J1={}
for m in (0,1,2):
    sI,sE=SC[m]; R=[rows(o,m) for o in P]
    for p in (0,1):
        nms=[j for j in JOB if j[0]==m and j[1]==p][0][2]; ks,W=FIT[m,p]; h=len(ks); wI=arb_mat([[W[i,j] for j in range(len(nms))] for i in range(h)]); wE=arb_mat([[W[h+i,j] for j in range(len(nms))] for i in range(h)])
        g=lambda q,s: arb_mat([[r[q][k]*s[k] for k in ks] for r in R]); a,da,e,de=g(0,sI)*wI,g(1,sI)*wI,g(2,sE)*wE,g(3,sE)*wE
        TR[m,p]=a; J0[m,p]=a-e; D=arb_mat([[4*PI*dens(o,m,nm) for nm in nms] for o in P]); J1[m,p]=de-da+D
out('values at %d points'%NQ)
# ---- strip: cover {0<=Re th<=pi/2, 0<=Im th<=a} by balls, polynomials by Taylor shift; bounds of every function used
def mono(c):
    p0,p1=arb_poly([1]),arb_poly([0,1]); s=p0*c[0]+p1*c[1]; x=arb_poly([0,1])
    for n in range(1,len(c)-1): p0,p1=p1,(x*p1*(2*n+1)-p0*n)*(1/arb(n+1)); s+=p1*c[n+1]
    return s
b,z=mono(B),mono(Z); T=arb_poly([0,1]); s2=arb_poly([1,0,-1]); b1,z1=b.derivative(),z.derivative(); b2,z2=b1.derivative(),z1.derivative(); rho2=s2*b*b; Ct=arb_poly([C]); nzs=T*b-s2*b1   # nu_z*sp, nu_rho*sp=sin*z1
polys=dict(b=b,z=z,z1=z1,nzs=nzs,sp2=nzs*nzs+s2*z1*z1,Ra=rho2+(z+Ct)*(z+Ct),Rb=rho2+(z-Ct)*(z-Ct),xns=s2*b*z1+z*nzs,na=s2*b*z1+(z+Ct)*nzs,nb=s2*b*z1+(z-Ct)*nzs,k1n=z1*(s2*(b+T*b1*3-s2*b2)+T*nzs)-nzs*s2*z2,x2=rho2+z*z,s2=s2,pe=z1*z1-b*b-T*b*b1*2+s2*b1*b1); polys['nh1']=b1*polys['sp2']-b*polys['sp2'].derivative()*(arb(1)/2)
polys={k:acb_poly([acb(c) for c in p.coeffs()]) for k,p in polys.items()}
def shift(p,c,r):
    q=p(acb_poly([c,1])).coeffs(); s=arb(0); w=arb(r)
    for a in q[1:]: s+=abs(a)*w; w*=r
    return q[0],U(s)
def root(c,r):   # square root on the disc (principal branch, real part of the disc positive after rotation is not needed: require Re>0)
    if not Lw(c.real)-r>0: raise ZeroDivisionError
    m=c.sqrt(); e=U(r/m.real); return m,e
def absup(c,r): return U(abs(c)+r)
def absin(c,r): return Lw(abs(c)-r)
class Strip:
    def __init__(s): s.v={}
    def add(s,k,v): v=U(v); s.v[k]=v if k not in s.v or v>s.v[k] else s.v[k]
MB=Strip()
def majorP(m,X_): p,_=pfam(m,X_) if X_>1 else (None,None); return p
def ball(c,r):   # t in disc(c,r)
    q={k:shift(p,c,r) for k,p in polys.items()}; sp,spr=root(*q['sp2']); Ra,Rar=root(*q['Ra']); Rb,Rbr=root(*q['Rb']); isp=1/absin(sp,spr); iRa=1/absin(Ra,Rar); iRb=1/absin(Rb,Rbr); A=lambda k: absup(*q[k]); ib=1/absin(*q['b'])
    xc,xr=(Ra+Rb)/(2*C),(Rar+Rbr)/(2*C); ec,er=(Ra-Rb)/(2*C),(Rar+Rbr)/(2*C); lo=Lw(xc.real)-xr
    if not lo>1: raise ZeroDivisionError
    Xx=U((abs(xc-1)+abs(xc+1))/2+xr); Xe=U((abs(ec-1)+abs(ec+1))/2+er); sn=U((absup(*q['s2'])).sqrt()); rr=sn*A('b'); nr=sn*A('z1')*isp; nz=A('nzs')*isp
    gr=M*(math.acosh(f(Xe))+math.acosh(f(Xx)))-M*0
    dx=(A('na')*isp*iRa+A('nb')*isp*iRb)/(2*C); de=dx; o={}
    o['k1']=A('k1n')*isp**3; o['k2']=A('z1')*isp*ib; o['nr']=nr; o['nz']=nz; o['xn']=A('xns')*isp; o['one']=arb(1); o['mu']=A('b')*U(abs(sp)+spr); o['x2']=A('x2'); o['r']=rr; o['z']=A('z'); tt=U(abs(c)+r); Tt=U((abs(c-1)+abs(c+1))/2+r)
    for m in (0,1,2):
        px,pe=pfam(m,Xx)[0],pfam(m,Xe)[0]; px1,pe1=pfam(m+1,Xx)[0],pfam(m+1,Xe)[0]; q_=[abs(a) for a in qfam(m,lo)[0].values()]; qq,dqq=qfam(m,lo); sI,sE=SC[m]; rm=rr**m; dr=m*rr**(m-1)*nr if m else arb(0)
        for p in (0,1):
            nms=[j for j in JOB if j[0]==m and j[1]==p][0][2]; ks,W=FIT[m,p]; h=len(ks); y=ylm_abs(m,Tt)
            tI=[];tE=[];uI=[];uE=[]
            for k in ks:
                n=m+k; a1=px1[n] if n>m else arb(0); a2=pe1[n] if n>m else arb(0); Q0=abs(qq[n]); Q1=abs(dqq[n])
                tI.append(U(rm*px[n]*pe[n]*sI[k])); tE.append(U(rm*Q0*pe[n]*sE[k])); uI.append(U((dr*px[n]*pe[n]+rm*(a1*pe[n]*dx+px[n]*a2*de))*sI[k])); uE.append(U((dr*Q0*pe[n]+rm*(Q1*pe[n]*dx+Q0*a2*de))*sE[k]))
            for j,nm in enumerate(nms):
                I=sum((abs(W[i,j])*tI[i] for i in range(h)),arb(0)); E=sum((abs(W[h+i,j])*tE[i] for i in range(h)),arb(0)); dI=sum((abs(W[i,j])*uI[i] for i in range(h)),arb(0)); dE=sum((abs(W[h+i,j])*uE[i] for i in range(h)),arb(0))
                den=o[nm] if isinstance(nm,str) else y[nm-m]*sn**m
                MB.add(('J',m,p,j),I+E); MB.add(('D',m,p,j),dI+dE+4*PI*den); o['T',m,p,j]=I
    v=(o['T',0,0,0]+rr*o['T',1,0,0]+o['z']*o['T',0,1,0])/2; dv=nr*o['T',1,0,0]+nz*o['T',0,1,0]; W_=o['k1']**2+o['k2']**2+kap*dv
    MB.add('res',o['k1']+o['k2']+kap*v+abs(lam)); MB.add('U',o['mu']*W_); MB.add('Us2',o['mu']*W_*sn*sn+20); MB.add('W',W_); MB.add('mu',o['mu']); MB.add('k1',o['k1']); MB.add('k2',o['k2']); MB.add('en',o['mu']*(o['x2']*o['xn']/4+(v*o['xn']/3+o['x2']*dv/6)/2)); MB.add('hc',A('b')*isp); MB.add('h1',A('nh1')*isp**3); MB.add('eh',A('pe')*isp*ib); MB.add('r2W',rr*rr*(W_+1)+12*A('b')*isp*A('s2')+9); MB.add('ih',ib*U(abs(sp)+spr)); MB.add('x2',o['x2']); MB.add('xn',o['xn']); MB.add('sp',U(abs(sp)+spr))
    for m,p,nms in JOB:
        for j,nm in enumerate(nms): MB.add(('S',m,p,j),o['mu']*o['T',m,p,j]*(1 if m==0 else 1/arb(1)))
def ylm_abs(m,x):   # |y_l/sin^m| <= value at x>=1 (positive Chebyshev expansion)
    return [abs(a) for a in ylm(m,max(DEN[m]),x)]
def strip(a):
    stack=[(i*math.pi/2/24,(i+1)*math.pi/2/24,0.,a) for i in range(24)]; cnt=0; TINY=1e-5
    while stack:
        u0,u1,v0,v1=stack.pop(); cu,cv=(u0+u1)/2,(v0+v1)/2; hr=math.hypot(u1-u0,v1-v0)/2*1.0000001; th=acb(cu,cv); c=th.cos(); r=U(abs(th.sin())*hr+(arb(cv+hr).cosh())*hr*hr)   # |cos(th+d)-cos th| <= |sin th||d|+cosh |d|^2/2*...
        ok=hr<0.012
        if ok:
            try: ball(c,r); cnt+=1
            except ZeroDivisionError: ok=False
        if not ok:
            if hr<TINY: raise RuntimeError('strip')
            um,vm=cu,cv; stack+=[(u0,um,v0,vm),(um,u1,v0,vm),(u0,um,vm,v1),(um,u1,vm,v1)]
    return cnt
nb=strip(a_); a=arb(a_); out('strip a=%g covered by %d balls; bounds: J %.1e D %.1e res %.1e U %.1e'%(a_,nb,max(f(MB.v[k]) for k in MB.v if k[0]=='J'),max(f(MB.v[k]) for k in MB.v if k[0]=='D'),f(MB.v['res']),f(MB.v['U'])))
alias=lambda Mb: U(Mb*8*(-a*2*NQ+a).exp()/(1-(-a).exp()))   # |f-I_N f| and coefficient aliasing, N=4 NQ points
CT={}
def cosmat(kind):   # kind: (parity in t, odd power of sin). f=sin^q * g(t), g of parity p. cosine/sine modes
    if kind not in CT:
        p,q=kind; ms=[k for k in range(0 if q==0 else 1,2*NQ) if k%2==(p if q==0 else 1-p)][:NQ]; CT[kind]=(ms,arb_mat([[ (o.th*k).cos()*(arb(2) if k else arb(1))/NQ if q==0 else (o.th*k).sin()*2/NQ for o in P] for k in ms]))
    return CT[kind]
def coefs(cols,kind):   # list of value columns -> coefficient matrix (modes x columns)
    ms,A=cosmat(kind); return ms,A*arb_mat([[c[i] for c in cols] for i in range(NQ)])
def sups(cols,kind,Ms):
    ms,Cf=coefs(cols,kind); return [U(sum((abs(Cf[i,j]) for i in range(len(ms))),arb(0))+alias(Ms[j])) for j in range(len(cols))]
def ranges(col,kind,Mb):   # range by node values + derivative of the interpolant on half a step
    ms,Cf=coefs([col],kind); d1=sum((abs(Cf[i,0])*ms[i] for i in range(len(ms))),arb(0)); e=U(d1*PI/(4*NQ)*1+alias(Mb)); lo=small(col)-e; hi=big(col)+e; return Lw(lo),U(hi)
exec(open(__file__.replace('prog2.py','prog2b.py')).read())
