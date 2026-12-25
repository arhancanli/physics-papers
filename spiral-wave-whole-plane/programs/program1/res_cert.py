# rigorous weighted residual of ubar at one omega (arb): cells r<Rs by exact quadrature, Hermite correction at Rs, series r>=Rs
import numpy as np, sys, os, time, pickle
from flint import arb, acb, acb_poly, arb_mat, acb_mat, arb_poly, ctx
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ubar import Ubar, logWp
ctx.prec=110; t0=time.time()
ub=Ubar(sys.argv[1]); ser=pickle.load(open(sys.argv[2],'rb')); out=sys.argv[3]; om=arb(ub.om); assert ub.om==ser['om']; A_,B_,E_=arb(4)/5,arb(1)/20,arb(3)/100; I=acb(0,1); MU=ub.MU; nb=ub.nb; h=arb(ub.h); hh=h/2; J=ub.J; pi=arb.pi()
lw=logWp(1+ub.h*(np.arange(J+1)-.5)); lw[0]=0.
def gl(n): # Gauss-Legendre nodes and weights
    r=[arb.legendre_p_root(n,i,weight=True) for i in range(n)]; return [x for x,w in r],[w for x,w in r]
def legc(n): # coefficients of P_n
    p=[arb_poly([1]),arb_poly([0,1])]
    for k in range(1,n): p.append((arb_poly([0,2*k+1])*p[k]-k*p[k-1])*(arb(1)/(k+1)))
    return p[n]
def integ(p): q=p.integral(); return q-arb_poly([q(arb(-1))])
def fourier_res(u,extra): # u: modes m>=0 of u (list acb); extra: linear part; returns 2 pi sum |F_m|^2 with F=extra+f(u,Ku)
    full=lambda c: acb_poly([c[-m].conjugate() if m<0 else c[m] for m in range(-MU,MU+1)]); v=[c/(1-I*om*m) for m,c in enumerate(u)]; U=full(u); V=full(v); one=acb_poly([0]*MU+[1]); 
    w=U-(V+one*B_)*(1/A_); f=U*(one-U); g=f*w  # modes shifted by 3 MU
    s=arb(0)
    for m in range(0,3*MU+1):
        c=g[m+3*MU]/E_+(extra[m] if m<=MU else 0); s+=(1 if m==0 else 2)*(c.real*c.real+c.imag*c.imag)
    return 2*pi*s
C=lambda z: acb(float(z.real),float(z.imag)); tot=arb(0); worst=[]; cells=[]
# cell 0: z=sum c_i nrm r^m (1-t)^2 P_i^{(4,m)}(2t-1) + V,S part
from newton_fe import Disk0
D=Disk0(ub.D0,MU,ub.h,60); nq=(3*(MU+8)+2)//2+4; xs,ws=gl(nq)
def jac(i,a,b,x): return x.jacobi_p(i,a,b)
ts=[(x+1)/2 for x in xs]; urow=[[None]*(MU+1) for _ in ts]; ex=[[None]*(MU+1) for _ in ts]
for m in range(MU+1):
    k=D.nbb(m); cf=[C(ub.c0[m][i]*1.0) for i in range(k)]; nr=[arb(float(D.nrm[m][i])) for i in range(k)]; V=C(ub.nod[0,0,m])*hh**arb(1.5); Sl=C(ub.nod[0,1,m])*hh**arb(.5); be=(Sl-V/2-m*V)/2
    gk=[C(z) for z in ub.g0[m][:k+1]]
    for q,t in enumerate(ts):
        x=xs[q]; r=t.sqrt(); rm=r**m; u=(V+be*(t-1)); l=4*(m+1)*be
        for i in range(k):
            f0=jac(i,4,m,x); f1=jac(i-1,5,m+1,x)*(i+4+m+1) if i>=1 else arb(0); f2=jac(i-2,6,m+2,x)*(i+4+m+1)*(i+4+m+2) if i>=2 else arb(0)
            a0,a1,a2=(1-t)**2,-2*(1-t),arb(2); q0=a0*f0;q1=a1*f0+a0*f1;q2=a2*f0+2*a1*f1+a0*f2; u+=cf[i]*nr[i]*q0; l+=cf[i]*nr[i]*4*(t*q2+(m+1)*q1)
        g=sum((gk[i]*(arb(2*(m+2*i+1))).sqrt()*jac(i,0,m,x) for i in range(k+1)),acb(0)); urow[q][m]=u*rm; ex[q][m]=(l+I*om*m*u-arb(ub.s)*g)*rm
c0=arb(0)
for q in range(nq): c0+=ws[q]/4*fourier_res(urow[q],ex[q])
cells.append(float(c0.abs_upper())**.5); print('cell 0: L2 residual %.2e'%cells[0],'time %.0f'%(time.time()-t0),flush=True)
# cells j>=1
nq=int((2*3*(nb+3)+26)/2)+2; xs,ws=gl(nq); P=[arb_poly([2,-3,0,1])*(arb(1)/4),arb_poly([1,-1,-1,1])*(arb(1)/4)]
for i in range(2,nb+2): P.append(integ(integ(legc(i)))*(arb(2*i+1)/2).sqrt())
P+=[arb_poly([2,3,0,-1])*(arb(1)/4),arb_poly([-1,-1,1,1])*(arb(1)/4)]
B0=[[p(x)*hh**arb(1.5) for x in xs] for p in P]; B2=[[p.derivative().derivative()(x)*hh**arb(-.5) for x in xs] for p in P]; M0=acb_mat([[acb(B0[b][q]) for b in range(nb+4)] for q in range(nq)]); M2=acb_mat([[acb(B2[b][q]) for b in range(nb+4)] for q in range(nq)])
def coefs(j): return acb_mat([[C(z) for z in ub.nod[j-1,0]],[C(z) for z in ub.nod[j-1,1]]]+[[C(z) for z in ub.cell[j,b]] for b in range(nb)]+[[C(z) for z in ub.nod[j,0]],[C(z) for z in ub.nod[j,1]]])
for j in range(1,J+1):
    c=coefs(j); Z=M0*c; Z2=M2*c; s=arb(0)
    for q in range(nq):
        r=1+h*(j-1)+hh*(xs[q]+1); rt=r.sqrt(); s+=ws[q]*hh*fourier_res([Z[q,m]/rt for m in range(MU+1)],[(Z2[q,m]+((arb(1)/4-m*m)/(r*r)+I*om*m)*Z[q,m])/rt for m in range(MU+1)])*r
    cells.append(float(s.abs_upper())**.5)
    if j%30==0: print('cell',j,'%.2e'%cells[-1],'time %.0f'%(time.time()-t0),flush=True)
W=np.exp(lw); rho1=float(np.sqrt((W*W*np.array(cells)**2).sum()))*(1+1e-10); print('weighted residual r<Rs: %.3e'%rho1,'largest weighted cells',sorted([(float('%.1e'%(W[j]*cells[j])),j) for j in range(J+1)])[-3:],flush=True)
# mismatch at Rs: exact series value and slope against nodal data
Rs=arb(ub.Rs); hp=ser['hp']; a=[arb(x)+arb(0,y) for x,y in hp['as_']]; Jx=len(a)-1; N=ser['N']; ph=a[0]*Rs+a[1]*Rs.log()-sum((a[i]*Rs**(1-i)/(i-1) for i in range(2,Jx+1)),arb(0))+arb(ub.t0); ar=sum((a[i]*Rs**(-i) for i in range(Jx+1)),arb(0)); mis=arb(0); mis2=arb(0); vals=[]
bn=lambda b: (sum((w*x*x for w,x in zip(ws,b)),arb(0))*hh).sqrt()
nV,nV2,nS,nS2=bn(B0[-2]),bn(B2[-2]),bn(B0[-1]),bn(B2[-1]); T=[sum(ser['DR'][j][e]*float(ub.Rs)**-j for j in range(Jx+1)) for e in range(3)]
wm=arb(0); hi=arb(0)
for m in range(0,N+1):
    qm=[acb(arb(hp['qs'][j][N+m][0])+arb(0,hp['qrs'][j][N+m]),arb(hp['qs'][j][N+m][1])+arb(0,hp['qrs'][j][N+m])) for j in range(Jx+1)]; e=(I*m*ph).exp(); g=sum((qm[j]*Rs**(-j) for j in range(Jx+1)),acb(0)); gr=sum((qm[j]*(-j)*Rs**(-j-1) for j in range(Jx+1)),acb(0)); u=g*e; d=(gr+I*m*ar*g)*e
    V=Rs.sqrt()*u/hh**arb(1.5); Sx=(Rs.sqrt()*d+u/2/Rs.sqrt())/hh**arb(.5); 
    dV=V-(C(ub.nod[J,0,m]) if m<=MU else 0); dS=Sx-(C(ub.nod[J,1,m]) if m<=MU else 0); L=abs(dV)*(nV2+(arb(m*m)/(Rs-h)**2+om*m+33)*nV)+abs(dS)*(nS2+(arb(m*m)/(Rs-h)**2+om*m+33)*nS); mis+=(1 if m==0 else 2)*2*pi*L*L
tailm=(T[2]+T[1]+T[0])*200.; mis=(float(mis.abs_upper())**.5+tailm)*float(W[J])*1.05; print('mismatch at Rs, weighted: %.3e (tail modes %.1e)'%(mis,tailm))
# series residual r>=Rs: majorants in l1: n_j=|Q_j|, d_j,e_j first and second derivatives
ab=lambda j,e: float(sum((abs(complex(ser['qc'][j][N+m]))+ser['qr'][j][N+m])*abs(m)**e for m in range(-N,N+1))+ser['DR'][j][e]); n0=[ab(j,0) for j in range(Jx+1)]; n1=[ab(j,1) for j in range(Jx+1)]; n2=[ab(j,2) for j in range(Jx+1)]; aa=[abs(x)+y for x,y in ser['a']]
co=lambda x,y: np.convolve(x,y); q=np.array(n0); w=q*(1+1/.8); w[0]+=.05/.8; o=q.copy(); o[0]+=1; Rm=co(co(q,o),w)/.03; L=np.zeros(4*Jx+4); L[:len(Rm)]+=Rm; x=co(co(aa,aa),n2); L[:len(x)]+=x
for i in range(Jx+1):
    for j in range(Jx+1): L[i+j+1]+=aa[i]*abs(-2*j-i+1)*n1[j]
for j in range(Jx+1): L[j+2]+=n2[j]+abs(j*(j+1)-j)*n0[j]
L[:Jx+1]=0; rr=np.concatenate([np.arange(ub.Rs,400,.05),np.geomspace(400,1e7,4000)]); v=sum(L[j]*rr**-float(j) for j in range(Jx+1,len(L))); w_=np.where(rr<=399,np.exp(logWp(np.minimum(rr,399.))),0); W4=np.exp(logWp(399.))[0]; w_=np.where(rr>399,W4*(rr/399.)**12.,w_); y=(w_*v)**2*rr*2*np.pi; ser_r=float(np.sqrt((np.maximum(y[1:],y[:-1])*np.diff(rr)).sum()))*1.05
print('series residual r>=Rs, weighted: %.3e (order %d term at Rs %.1e)'%(ser_r,Jx+1,L[Jx+1]*ub.Rs**-(Jx+1.)))
rho=float(np.sqrt(rho1**2+ser_r**2)+mis); print('RESULT residual omega %.15f s %.6e rho_w <= %.3e'%(ub.om,ub.s,rho),'time %.0f'%(time.time()-t0)); pickle.dump(dict(om=ub.om,s=ub.s,rho=rho,cells=cells),open(out,'wb'))
