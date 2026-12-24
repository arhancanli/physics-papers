# Program two of the certificate for Theorem 4 (fixed-point complex balls on Python integers, products by integer packing; only the standard library).
# usage: program_two.py eps tau Kx Kz P r1 r0 [bits]    (r0 may be "-")    reference run: program_two.py 3 0.1 30 30 130 1.0492 1.0490 720   (5 to 10 minutes, 110 MB)
# It shares no code with program one: the dust variables are eliminated by hand, the eigenvalue is enclosed by a Rouche argument, the coverings are different, and the
# system N<=MN+b is closed by substitution. The coefficients, the remainder and the difference of Xbar are enclosed; the two coverings (lower bounds of gbar and Jbar)
# evaluate trigonometric sums in ordinary double precision with a flat allowance of 1e-9 (rounding is below 1e-11). A failed test ends with FAIL and exit status 1.
import sys, time, math, cmath, resource
def _hook(t,e,tb): print('RESULT program_two',*sys.argv[1:8],'FAIL',t.__name__,e); sys.stdout.flush(); sys.exit(1)
sys.excepthook=_hook
from fractions import Fraction as Fr
from math import isqrt
a=sys.argv; eps,tau,Kx,Kz=[Fr(s) for s in a[1:5]]; P=int(a[5]); r1=Fr(a[6]); r0=Fr(a[7]) if a[7]!='-' else None; B=int(a[8]) if len(a)>8 else 1000; T0=time.time(); ONE=1<<B
class C:                                   # |true-(x+iy)/2^B| <= e/2^B
    __slots__='x','y','e'
    def __init__(s,x,y=0,e=0): s.x,s.y,s.e=x,y,e
    def __add__(s,o): return C(s.x+o.x,s.y+o.y,s.e+o.e)
    def __sub__(s,o): return C(s.x-o.x,s.y-o.y,s.e+o.e)
    def __neg__(s): return C(-s.x,-s.y,s.e)
    def up(s): return isqrt(s.x*s.x+s.y*s.y)+1+s.e          # upper bound of the modulus
    def lo(s): return isqrt(s.x*s.x+s.y*s.y)-s.e
    def __mul__(s,o): return C((s.x*o.x-s.y*o.y)>>B,(s.x*o.y+s.y*o.x)>>B,((s.up()*o.e+o.up()*s.e)>>B)+4)
    def inv(s):
        n=s.x*s.x+s.y*s.y; l=s.lo(); assert l>0,'division'; u=C((s.x<<(2*B))//n,-(s.y<<(2*B))//n,2)
        return C(u.x,u.y,3+((s.e<<(2*B))//(l*(l+s.e)))+1)
    def __truediv__(s,o): return s*o.inv()
    def j(s): return C(-s.y,s.x,s.e)
    def z(s): return complex(s.x/ONE,s.y/ONE)
def q(v): v=Fr(v); return C((v.numerator<<B)//v.denominator,0,1)
def ci(n): return C(n<<B,0,0)
def scal(s,n): return C(s.x*n,s.y*n,s.e*abs(n))
def half(s): return C(s.x>>1,s.y>>1,(s.e>>1)+2)
def F(u): return u/ONE if isinstance(u,int) else u.z()
k2=Kx*Kx+Kz*Kz; ks=isqrt((k2.numerator<<(2*B))//k2.denominator); k=C(ks,0,2); nx=q(Kx)/k; nz=q(Kz)/k
D=(1+eps)**2+tau**2; ux,uy,wx,wy=2*eps*tau/D,-(1+eps*tau**2/D)/(1+eps),-2*tau/D,-(1-tau**2/D)/(1+eps); f=q(1/tau); ef=q(eps/tau); E1=q(eps)
Vn0,Vm0,Vy0,Um0,Uy0,c0=nx*q(wx),nz*q(wx),q(wy),nz*q(ux),q(uy),nx*q(ux); g0=c0-Vn0
sm=nz*q(2*(1+uy)); sy=-half(nx*c0+nz*Um0)            # drag-free acceleration of the gas in the equilibrium (q in the text)
def dust(m,j,Um,Uy):                                  # solves the dust rows for given gas amplitude
    A=m+f; Ap=A if j else A+ef; iA=A.inv(); iAp=Ap.inv()
    Vy=(f*Uy-half(nz*f*Um*iA))/(A+nx*nx*iAp+nz*nz*iA); Vn=scal(nx*Vy*iAp,2); Vm=(scal(nz*Vy,2)+f*Um)*iA; return Vn,Vm,Vy
Z=C(0); one=ci(1)
def rows(m,j):                                        # 2x2 matrix of the gas rows
    ikj=scal(k,j).j(); d=m+ikj*g0+ef; im=m.inv(); M=[[None]*2 for _ in range(2)]
    for col,(Um,Uy) in enumerate(((one,Z),(Z,one))):
        Vn,Vm,Vy=dust(m,j,Um,Uy); x=Vn*im; c=-(E1*Vn) if j==0 else Z
        M[0][col]=d*Um-scal(nz*Uy,2)-ef*Vm-ikj*sm*x; M[1][col]=d*Uy+half(nz*Um)+half(nx*c)-ef*Vy-ikj*sy*x
    return M
det=lambda M: M[0][0]*M[1][1]-M[0][1]*M[1][0]
# eigenvalue: search in floating point from a coarse set of starts, then Newton with difference quotient, then a rigorous disc (argument: mean value with derivative bound by Cauchy)
def fdet(z):
    K=float(ks/ONE); n1,n3=float(Kx)/K,float(Kz)/K; F_=float(1/tau); e_=float(eps); G=F(g0).real; A=z+F_; ik=1j*K; m11=[]
    def d(Um,Uy):
        Vy=(F_*Uy-n3*F_*Um/A/2)/(A+n1*n1/A+n3*n3/A); return 2*n1*Vy/A,(2*n3*Vy+F_*Um)/A,Vy
    q1,q2=F(sm).real,F(sy).real; dd=z+ik*G+e_*F_; r=[]
    for Um,Uy in ((1,0),(0,1)):
        Vn,Vm,Vy=d(Um,Uy); r.append((dd*Um-2*n3*Uy-e_*F_*Vm-ik*q1*Vn/z,dd*Uy+n3*Um/2-e_*F_*Vy-ik*q2*Vn/z))
    return r[0][0]*r[1][1]-r[1][0]*r[0][1]
roots=set()
for a_ in (.02,.1,.25,.5,.9):
    for b_ in [x/8 for x in range(-16,17)]:
        z=complex(a_,b_)
        try:
            for _ in range(60):
                h=1e-6; w=fdet(z); dz=w*2*h/(fdet(z+h)-fdet(z-h)); z-=dz
                if abs(dz)<1e-13: break
            if z.real>1e-4 and abs(dz)<1e-9: roots.add((round(z.real,9),round(z.imag,9)))
        except (ZeroDivisionError,OverflowError): pass
z=max(roots); mu=C(int(z[0]*2**60)<<(B-60),int(z[1]*2**60)<<(B-60),0); h=C(1<<(B-B//3),0,0)
dq=None
for _ in range(30):
    w=det(rows(mu,1)); dq=(det(rows(mu+h,1))-det(rows(mu-h,1)))/scal(h,2); s=w/dq; mu=C(mu.x-s.x,mu.y-s.y,0)
    if s.up()<1<<30: break
# rigorous: on the disc |z-mu|<=R the function D is holomorphic (balls below contain no zero of the denominators), |D|<=Mx, so |D'(z)-D'(mu)|<=Mx*4*rho/R^2-type bounds
R=1<<(B-20); Mx=det(rows(C(mu.x,mu.y,R),1)).up(); h2=C(1<<(B-60),0,0); d0=(det(rows(mu+h2,1))-det(rows(mu-h2,1)))/scal(h2,2)
rt=R/ONE; Mxf=Mx/ONE*1.0001; h2f=2.0**-60; low=d0.lo()/ONE*0.9999-8*Mxf*h2f**2/rt**3; w=det(rows(mu,1)).up(); rho=(4*w/ONE)/low if w else 0
rhoi=max(int(Fr(4*w,1)/Fr(low)),1<<20); assert low>0 and 8*Mxf*(rhoi/ONE)/rt**2<low/4,'eigenvalue disc'       # |D(z)|>=|D'(mu)||z-mu|-..>|D(mu)| on |z-mu|=rho: Rouche
mu=C(mu.x,mu.y,rhoi); sig=C(mu.x,0,mu.e); nu=C(mu.y,0,mu.e); print('mode sigma=%.15f nu=%.15f, enclosure radius 2^%d'%(F(sig).real,F(nu).real,rhoi.bit_length()-B)); assert sig.x>0
# ---- polynomials: coefficient lists over j=p-2m, one common error per polynomial
W=2*B+64; WB=W//8 if W%8==0 else None
if WB is None: W+=8-W%8; WB=W//8
MSK=(1<<W)-1; HF=1<<(W-1)
def pack(v):
    cy=0; o=[]
    for c in v: d=c+cy; o.append((d&MSK).to_bytes(WB,'little')); cy=d>>W
    return int.from_bytes(b''.join(o),'little')+(cy<<(W*len(v)))
def unpack(n,L):
    neg=n<0; n=-n if neg else n; by=n.to_bytes(WB*(L+1),'little'); cy=0; o=[]
    for i in range(L):
        d=int.from_bytes(by[i*WB:(i+1)*WB],'little')+cy
        if d>=HF: d-=1<<W; cy=1
        else: cy=0
        o.append(-d if neg else d)
    return o
class Pol:
    def __init__(s,cs):
        s.n=len(cs); s.e=max(c.e for c in cs); s.re=[c.x for c in cs]; s.im=[c.y for c in cs]; s.R=pack(s.re); s.I=pack(s.im); s.S=s.R+s.I; s.l=sum(isqrt(x*x+y*y)+1 for x,y in zip(s.re,s.im)); s.L=s.l+s.n*s.e
def addprod(acc,A,Bp):                                 # acc=[re int,im int,err scaled by 2^B]
    rr=A.R*Bp.R; ii=A.I*Bp.I; ss=A.S*Bp.S; acc[0]+=rr-ii; acc[1]+=ss-rr-ii; acc[2]+=A.l*Bp.e+Bp.l*A.e+min(A.n,Bp.n)*A.e*Bp.e
def close(acc,L): 
    x=unpack(acc[0],L); y=unpack(acc[1],L); e=(acc[2]>>B)+3; return [C(u>>B,v>>B,e) for u,v in zip(x,y)]
co=lambda c: C(c.x,-c.y,c.e)
pol={}; amp=[None]*(P+1); cc=[Z]*(P+1); FN={}
def store(p,v):                                        # v[m]=(x,Vn,Vm,Vy,Um,Uy)
    amp[p]=v; c=-(E1*v[p//2][1]) if p%2==0 else Z; c=C(c.x,0,c.e); cc[p]=c; o={n:[] for n in ('xa','ga','hm','hy','um','uy')}
    for m,w in enumerate(v):
        j=p-2*m; t=C(p*mu.x,j*mu.y,(p+abs(j))*mu.e); ik=scal(k,j).j(); c_=c if j==0 else Z
        o['xa'].append(ik*w[0]); o['ga'].append(c_-w[1]); o['hm'].append(t*w[4]-scal(nz*w[5],2)); o['hy'].append(t*w[5]+half(nz*w[4]+nx*c_)); o['um'].append(ik*w[4]); o['uy'].append(ik*w[5])
    for n in o: pol[n,p]=Pol(o[n])
M1=rows(mu,1); Uy=one; Um=-(M1[0][1]/M1[0][0]); Vn,Vm,Vy=dust(mu,1,Um,Uy); x=Vn/mu; s=(k.j()*x).inv(); v=[half(w*s) for w in (x,Vn,Vm,Vy,Um,Uy)]; store(1,[v,[co(w) for w in v]])
def nonlin(p,lo,hi):
    r=[]
    for h_,u_ in (('hm','um'),('hy','uy')):
        acc=[0,0,0]
        for i in range(lo,hi+1): addprod(acc,pol['xa',i],pol[h_,p-i]); addprod(acc,pol['ga',i],pol[u_,p-i])
        r.append(acc)
    return r
for p in range(2,P+1):
    N=[close(ac,p+1) for ac in nonlin(p,1,p-1)]; v=[None]*(p+1)
    for m in range(p//2+1):
        j=p-2*m; t=C(p*mu.x,j*mu.y,(p+j)*mu.e); M=rows(t,j); i=det(M).inv(); b1,b2=-N[0][m],-N[1][m]
        Um=(b1*M[1][1]-b2*M[0][1])*i; Uy=(M[0][0]*b2-M[1][0]*b1)*i
        if j==0: Um=C(Um.x,0,Um.e); Uy=C(Uy.x,0,Uy.e)
        Vn,Vm,Vy=dust(t,j,Um,Uy); x=Vn/t; v[m]=(x,Vn,Vm,Vy,Um,Uy)
        if j==0: v[m]=tuple(C(w.x,0,w.e) for w in v[m])
        else: v[p-m]=tuple(co(w) for w in v[m])
    store(p,v)
    if p%25==0: print('  order',p,'error 2^%d'%(max(w.e for w in v[0]).bit_length()-B),'%.0f s'%(time.time()-T0),flush=True)
# ---- norms, as upper bounds in rational numbers of moderate size
U=lambda n: Fr((n>>(B-90))+1,1<<90)                    # upper bound of an integer/2^B
rr=[r1**0]; 
for p in range(1,2*P+1): rr.append(Fr(math.ceil(rr[-1]*r1*2**90),2**90))
sgU=U(mu.x+mu.e); sgL=Fr(((mu.x-mu.e)>>(B-90)),1<<90); nuU=U(abs(mu.y)+mu.e); kU=U(k.up()); nX,nZ=U(nx.up()),U(nz.up()); fU=1/tau
def nrm(n,wt=lambda p,j:1): return sum((sum(U(c.up())*wt(p,abs(p-2*m)) for m,c in enumerate(C(x,y,pol[n,p].e) for x,y in zip(pol[n,p].re,pol[n,p].im)))*rr[p] for p in range(1,P+1)),Fr(0))
def nra(i,i2=None): return sum((sum(U((w[i] if i2 is None else w[i]-w[i2]).up()) for w in amp[p])*rr[p] for p in range(1,P+1)),Fr(0))
B2=360                                                  # residual with coefficients rounded to 360 bits
def rnd(P_): 
    sh=B-B2; Q=object.__new__(Pol); Q.n=P_.n; Q.e=(P_.e>>sh)+2; Q.re=[x>>sh for x in P_.re]; Q.im=[x>>sh for x in P_.im]; Q.L=(P_.L>>sh)+4*P_.n; return Q
def l1prod(p):
    tot=[]
    for h_,u_ in (('hm','um'),('hy','uy')):
        X=[0]*(p+1); Y=[0]*(p+1); e=0
        for i in range(p-P,P+1):
            for A,Bq in ((sm_[('xa',i)],sm_[(h_,p-i)]),(sm_[('ga',i)],sm_[(u_,p-i)])):
                e+=A.L*Bq.e+Bq.L*A.e
                acc=[0,0,0]; addprod2(X,Y,A,Bq)
        s=sum(isqrt(x*x+y*y)+1 for x,y in zip(X,Y))+(p+1)*e; tot.append(Fr(s>>(2*B2-400),1<<400)+Fr(1,1<<400))
    return tot
w2=2*B2+64; w2+=8-w2%8
def pk(v): return sum(c<<(w2*i) for i,c in enumerate(v))
def up2(n,L):
    o=[]; hf=1<<(w2-1); mk=(1<<w2)-1
    for i in range(L):
        d=n&mk; n>>=w2
        if d>=hf: d-=1<<w2; n+=1
        o.append(d)
    return o
def addprod2(X,Y,A,Bq):
    rr_=A.pr*Bq.pr; ii=A.pi*Bq.pi; ss=(A.pr+A.pi)*(Bq.pr+Bq.pi); 
    for i,(x,y) in enumerate(zip(up2(rr_-ii,len(X)),up2(ss-rr_-ii,len(X)))): X[i]+=x; Y[i]+=y
# coefficients of order p are of size r1^-p: rescale by powers of two so that 360 bits suffice
sm_={}
for (n,p),Pq in pol.items(): Q=rnd(Pq); Q.pr=pk(Q.re); Q.pi=pk(Q.im); sm_[n,p]=Q
Rm=Ry=Fr(0)
for p in range(P+1,2*P+1): a1,a2=l1prod(p); Rm+=a1*rr[p]; Ry+=a2*rr[p]
Sm=U(sm.up())+nrm('hm'); Sy=U(sy.up())+nrm('hy'); J_=lambda p,j:j; Tt=lambda p,j:p*sgU+j*nuU
Smz,Syz,Smt,Syt,gz,gt=nrm('hm',J_),nrm('hy',J_),nrm('hm',Tt),nrm('hy',Tt),nrm('ga',J_),nrm('ga',Tt); gM=U(g0.up())+nrm('ga'); gp=nrm('ga',lambda p,j:p)/1; xz=nrm('xa',J_); xp=nrm('xa',lambda p,j:p)
# floating evaluation with an explicit error allowance: coefficients < 10, sums of at most 2 P^2 terms, relative error 1e-15 each
FN={n:[[(c/ONE) for c in pol[n,p].re]+[] for p in range(1,P+1)] for n in ('ga','xa')}; FI={n:[[(c/ONE) for c in pol[n,p].im] for p in range(1,P+1)] for n in ('ga','xa')}
def ev(n,r,z,base):                                   # cos/sin sums; harmonics collected first
    H=[0j]*(P+1); rp=1.0
    for p in range(1,P+1):
        rp*=r; re,im=FN[n][p-1],FI[n][p-1]
        for m in range(p//2+1):
            j=p-2*m; H[j]+=rp*complex(re[m],im[m])*(2 if j else 1)
    return H
def line(n,r,base):
    H=ev(n,r,0,base); return lambda z: base+sum((h*cmath.exp(1j*j*z)).real for j,h in enumerate(H))
ERR=1e-9
def lower(n,base,rmax,target,lz,lp):                   # proves value>=target on r<=rmax: radial strips, then angular subdivision
    cells=0; r=float(rmax); tp=2*math.pi
    while True:
        # strip [r2,r]: value change <= lp*log(r/r2)  (derivative r d/dr bounded by lp)
        g=line(n,r,base); st=[(tp*(i+.5)/64,tp/128) for i in range(64)]; mn=1e9
        while st:
            z,w=st.pop(); cells+=1; v=g(z); mn=min(mn,v-lz*w)
            if v-lz*w-ERR<target*1.0+max(0,(v-target)*0.5): st+=[(z-w/2,w/2),(z+w/2,w/2)]
            assert cells<400000 and v-ERR>target,(n,'target',v,r)
            if v-lz*w-ERR>=target+(v-target)*0.5: best[0]=min(best[0],v-lz*w-ERR)
        yield_=best[0]-target; best[0]=1e9; r2=r*math.exp(-0.99*yield_/lp)
        if base-lp*r2/float(rmax)>=target: return cells     # |sum| <= lp (r/rmax) for r<=rmax since every term has p>=1
        r=r2
best=[1e9]; fl=lambda x: float(x)*(1+1e-12)
g1=line('ga',float(r1),F(g0).real); gt_=0.8*min(g1(2*math.pi*i/200) for i in range(200)); ncell=lower('ga',F(g0).real,r1,gt_,fl(gz),fl(gp)); gm=Fr(gt_)*Fr(999999,1000000)
print('gbar >= %.6f on the strip (%d cells), gbar <= %.5f'%(float(gm),ncell,float(gM)))
lam=(P+1)*sgL; d=lam+fU; eta=Fr(1,2); et=tau/eps; km,ky=Sm/gm,Sy/gm; kzm,kzy=Smz/gm+Sm*gz/gm**2,Syz/gm+Sy*gz/gm**2; ktm,kty=Smt/gm+Sm*gt/gm**2,Syt/gm+Sy*gt/gm**2
bm=(U((Vm0-Um0).up())+nra(2,4))/gm; by=(U((Vy0-Uy0).up())+nra(3,5))/gm
# closed by substitution, all in terms of u=max(N_Um,N_Uy):  Vn<=A1 Vy, X,c,g from Vn, Vm from Vy,u, Vy from u
cv=eps*2*nX/(lam+(1+eps)*fU); A1=(2*nX+fU*cv)/d; y1=(fU/d+nZ/2/d*fU/d)/(1-nX/2/d*A1-nZ/2/d*2*nZ/d); vy=y1; vn=A1*vy; vm=(2*nZ*vy+fU)/d; xx=vn/lam; cx=cv*vy; gx=vn+cx
def th(kp,kt_,kz_,be,lin,v): return lin/lam+kp*cx/lam+kt_*xx/lam+v+gx*be+kp*xx+et*(1+eta)*gM*kU*kz_*xx+kp*xx
tm=th(km,ktm,kzm,bm,2*nZ,vm); ty=th(ky,kty,kzy,by,nZ/2+nX/2*cx,vy); Th=max(tm,ty); print('lambda %.3f closing factor %.4f residual %.2e %.2e'%(float(lam),float(Th),float(Rm),float(Ry))); 
ok=Th<1
if not ok: print('RESULT program_two',*a[1:8],'FAIL closing factor'); sys.exit(1)
u=et*(1+eta)*max(Rm,Ry)/(1-Th); assert gx*u<eta*gm; NX=xx*u; print('errors: X %.2e V %.2e U %.2e g %.2e'%(float(NX),float(max(vn,vm,vy)*u),float(u),float(gx*u)))
# caustic: difference of Xbar at two rational multiples of the wavelength, exact balls (unit roots by isqrt-free Taylor series)
l=line('xa',float(r1),1.0); zs=[2*math.pi*i/20000 for i in range(20000)]; coarse=min(range(0,20000,40),key=lambda i:l(zs[i])); i0=min(range(coarse-60,coarse+61),key=lambda i:l(2*math.pi*i/20000)); n0=[i for i in range(i0-1500,i0+1501) if l(2*math.pi*i/20000)<0]; ia,ib=(n0[0],n0[-1]) if len(n0)>1 else (i0,i0+1); print('Jbar<0 on',len(n0),'of 20000 points, min %.2e'%l(2*math.pi*i0/20000))
def pihi():
    at=lambda n:sum((-1)**i*((ONE<<20)//(n**(2*i+1)*(2*i+1))) for i in range(int((B+40)/(2*math.log2(n)))+2)); return (4*(4*at(5)-at(239)))>>20
PI=pihi()
def expi(num,den):
    x=C(2*PI*num//den,0,1<<12); t=one; s=one
    for i in range(1,B): 
        t=(t*x).j(); t=C(t.x//i,t.y//i,t.e//i+2); s=s+t
        if t.up()<1<<13 and i>40: break
    return C(s.x,s.y,s.e+(1<<16))
r1b=q(r1)
def X(num):
    e=expi(num,20000); pw=[one]
    for _ in range(P): pw.append(pw[-1]*e)
    s=0; er=0; rp=one
    for p in range(1,P+1):
        rp=rp*r1b
        for m in range(p//2+1):
            j=p-2*m; t=amp[p][m][0]*pw[j]*rp; s+=t.x*(2 if j else 1); er+=2*t.e
    return s,er
xb,eb=X(ib); xa,ea=X(ia); lk=(C(2*PI*(ib-ia)//20000,0,1<<12)/k); tot=lk.x+xb-xa; te=lk.e+eb+ea
print('Xbar(b)-Xbar(a) = %.6e, error %.1e, needed < -%.2e'%(tot/ONE,te/ONE,2*float(NX))); assert Fr(tot+te,ONE)<-2*NX,'caustic'
res='PASS'
if r0 is not None:
    lx=line('xa',float(r0),1.0); m0=min(lx(2*math.pi*i/4000) for i in range(4000)); j0=m0/4; best=[1e9]; nc=lower('xa',1.0,r0,j0,fl(xz),fl(xp)); pad=Fr(1,10**9); assert u<Fr(1,10**12)
    gs=gm/2; Uh=max(nra(4),nra(5))+pad; Fh=max(2*nZ*(U((q(1+uy)).up())+nra(5)),(nX*U(c0.up())+nZ*U(Um0.up())+nra(4)+sum(U(cc[p].up())*rr[p] for p in range(1,P+1)))/2)+pad; gts=gt+pad; Jm=1+nrm('xa'); Gs=nrm('xa',Tt); NV=max(vm,vy)*u; Ng=gx*u; Nc=cx*u; Ngt=(1+eps)*(2*vy*u+fU*Ng); dv=max(bm,by)*gm
    d1=u/gs+Uh*Ng/gs**2; dF=(2*u+Nc)/gs+Fh*Ng/gs**2; d2=(NV+u)/gs+dv*Ng/gs**2; d3=u*gts/gs**2+Uh*Ngt/gs**2+2*Uh*gts*Ng/gs**3; cG=2*nX/d; cJ=cG/lam
    al=fU*Uh/gs*cJ+((2+fU)+cG/2+fU*Fh/gs*cJ+fU*Uh/gs*cG+fU*Uh*gts/gs**2*cJ)/lam; be=fU*Jm*d1+(fU*Jm*dF+eps*fU**2*d2+fU*Gs*d1+fU*Jm*d3+2*fU*max(Rm,Ry)/gs)/lam
    if al<1 and cJ*be/(1-al)<Fr(j0)/2: print('lower bracket: %d cells, Jbar >= %.2e, alpha %.3f, |J-Jbar| <= %.2e'%(nc,j0,float(al),float(cJ*be/(1-al))))
    else: res='upper end PASS, lower end FAIL alpha %.3f'%float(al)
print('MB %.0f time %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,time.time()-T0)); print('RESULT program_two',*a[1:8],res); sys.exit(0 if res=='PASS' else 1)
