# Constants of block (II) for Appendix A, own code, double precision, fine quadrature.  usage: seven_constants.py [t [ell [output.json]]]
import numpy as np, json, sys
from numpy.polynomial.legendre import leggauss
t=float(sys.argv[1]) if len(sys.argv)>1 else 0.125
ell=float(sys.argv[2]) if len(sys.argv)>2 else 4.0
nm=6; d=64
def cop(j):
    m=np.zeros((d,d))
    for s in range(d):
        if s>>j&1: m[s^(1<<j),s]=(-1)**bin(s&((1<<j)-1)).count('1')
    return m
c=[cop(j) for j in range(nm)]           # j = 2*i+sigma
n=[x.T@x for x in c]; I=np.eye(d)
hop=lambda i,j:sum(c[2*i+s].T@c[2*j+s]+c[2*j+s].T@c[2*i+s] for s in(0,1))
k0=-t*hop(0,1)+t*hop(0,2)-sum((n[2*i]-I/2)@(n[2*i+1]-I/2) for i in range(3))
N=sum(n); Sz=sum(n[2*i]-n[2*i+1] for i in range(3))
par=np.diag((-1.0)**np.round(np.diag(N)))
a=[2*c[s]+c[2+s]+c[4+s] for s in(0,1)]
# eigenbasis inside (N,Sz) sectors
lab=[(int(round(N[i,i])),int(round(Sz[i,i]))) for i in range(d)]
E=np.zeros(d);V=np.zeros((d,d));L=[];q=0
for s in sorted(set(lab)):
    ix=[i for i in range(d) if lab[i]==s]
    w,v=np.linalg.eigh(k0[np.ix_(ix,ix)])
    for j in range(len(ix)): E[q]=w[j];V[ix,q]=v[:,j];L.append(s);q+=1
Eb=E.min();E-=Eb
NN=np.array([l[0] for l in L]);SS=np.array([l[1] for l in L])
ker=[i for i in range(d) if E[i]<1e-10]
print('kernel sectors',[L[i] for i in ker],'energies',E[ker])
odd=NN%2==1; even=~odd; isk=np.zeros(d,bool);isk[ker]=True
eo=E[odd].min(); ge=E[even&~isk].min(); print('e_o %.8f g_e %.8f  max E %.4f'%(eo,ge,E.max()))
A=[V.T@x@V for x in a]
fm=[i for i in ker if NN[i]==2][0]; fp=[i for i in ker if NN[i]==4][0]
# rho_{up,dn}(u)=<f-|a_up e^{-uk} a_dn|f+>
co=A[0][fm]*A[1][:,fp]; co2=A[1][fm]*A[0][:,fp]
js_=np.where(odd)[0]; print('antisymmetry of rho',max(abs((co+co2)[js_]@np.exp(-u*E[js_])) for u in(0,.3,1.,3.)))
nz=abs(co)>1e-13; ex,rr=E[nz],co[nz]
rho=lambda u:(np.exp(-np.multiply.outer(u,ex))*rr).sum(-1)
if rho(np.array(0.))<0: rr=-rr
sg=np.sign(rho(np.array(0.)))
J0=4*sum(rr[i]*rr[j]/(ex[i]+ex[j]) for i in range(len(ex)) for j in range(len(ex)))
def f2(e): return ell/e-(1-np.exp(-ell*e))/e**2
kap=4*sum(rr[i]*rr[j]*f2(ex[i]+ex[j]) for i in range(len(ex)) for j in range(len(ex)))
# xi: a_s^* e^{-uk} a_s in f+ and f-
gp=A[0][:,fp]**2; gm=A[0][:,fm]**2
xc=(gp-gm)/2; z=abs(xc)>1e-14
xi2=sum(xc[i]*xc[j]/(E[i]+E[j]) for i in np.where(z)[0] for j in np.where(z)[0]); al=16*xi2/J0
print('J0 %.8f alpha %.8f kappa %.8f zeta0 %.8f rho(0) %.6f all rho coefficients one sign: %s'%(J0,al,kap,kap/ell/J0,rho(np.array(0.)),bool((rr>0).all() or (rr<0).all())))
def alpha_(s): return np.linalg.norm(np.exp(s*E)[:,None]*A[0]*np.exp(-s*E)[None,:],2)
# two blocks: T_b=sum_s a_x^* a_y + hc;  JW: a_x=a(x)1, a_y=Pi(x)a ; in eigenbasis Pi diagonal
Pi=np.diag(np.where(odd,-1.,1.))
Tb=sum(np.kron(A[s].T@Pi,A[s]) for s in(0,1)); Tb=Tb+Tb.T
E2=(E[:,None]+E[None,:]).ravel(); lab2=[(NN[i]+NN[j],SS[i]+SS[j]) for i in range(d) for j in range(d)]
sec={}
for i,l in enumerate(lab2): sec.setdefault(l,[]).append(i)
blk=[(E2[ix],Tb[np.ix_(ix,ix)]) for ix in sec.values()]
def tau_(s): return max(np.linalg.norm(np.exp(s*e)[:,None]*m*np.exp(-s*e)[None,:],2) for e,m in blk if abs(m).max()>0)
sg_=np.linspace(0,ell/2,33); ta=np.array([tau_(s) for s in sg_]); aa=np.array([alpha_(s) for s in sg_])
print('tau',np.round(ta[::4],3)); print('alpha',np.round(aa[::2],4))
print('tau log-convex on the grid',bool((np.diff(np.log(ta),2)>-1e-9).all()),' even: tau(-1)-tau(1)=%.1e alpha(-1)-alpha(1)=%.1e'%(tau_(-1.)-tau_(1.),alpha_(-1.)-alpha_(1.)))
from scipy.interpolate import CubicSpline
lt=CubicSpline(sg_,np.log(ta)); la=CubicSpline(sg_,np.log(aa))
M=400; gx,gw=leggauss(M); 
fine=np.linspace(0,ell/2,4001); tf=np.exp(lt(fine)); If=np.concatenate([[0],np.cumsum((tf[1:]+tf[:-1])/2*np.diff(fine))])
Iq=lambda s:np.interp(np.abs(s),fine,If)
IL=If[-1]
# delta_n on a product grid, kink at t=t' handled by splitting in u=t-t'
nu=120; xu,wu=leggauss(nu); 
def delta(fun):   # int int |rho(|t-t'|)| fun(t,t') = 2 int_0^ell du |rho(u)| int_{-l/2}^{l/2-u} fun(t'+u,t') dt'
    tot=0
    for x,w in zip(xu,wu):
        u=ell*(x+1)/2; W=w*ell/2
        # split t' at -u and 0 (kinks of |t|)
        lo,hi=-ell/2,ell/2-u; pts=sorted(set([lo,hi]+[p for p in(-u,0.) if lo<p<hi]))
        inner=0
        for p0,p1 in zip(pts[:-1],pts[1:]):
            tp=p0+(p1-p0)*(xu+1)/2; inner+=(wu*(p1-p0)/2*fun(tp+u,tp)).sum()
        tot+=2*W*abs(rho(np.array(u)))*inner
    return tot
al_=lambda s:np.exp(la(np.abs(s)))
from math import factorial
C=[1.]
for j in range(1,40): C.append(C[-1]*(5*j+1))
dl=[delta(lambda x,y,n=n0:al_(x)*al_(y)*sum(C[i]*C[n-i]*(2*Iq(x))**i*(2*Iq(y))**(n-i)/factorial(i)/factorial(n-i) for i in range(n+1))) for n0 in range(13)]
d2pp=delta(lambda x,y:al_(x)*al_(y)*12*(Iq(x)+Iq(y))**2)
# zeroth order of the normalised slot operator
DD=np.zeros((d,d)); dE=E[:,None]-E[None,:]
for x,w in zip(xu,wu):
    u=ell*(x+1)/2;W=w*ell/2
    lo,hi=-ell/2,ell/2-u
    J=np.where(abs(dE)>1e-9,(np.exp(hi*dE)-np.exp(lo*dE))/np.where(abs(dE)>1e-9,dE,1),hi-lo)
    r=rho(np.array(u))
    m1=(A[0]*np.exp(-u*E)[None,:])@A[1]-(A[1]*np.exp(-u*E)[None,:])@A[0]
    DD+=W*r*np.exp(u*E)[:,None]*m1*J
DD*=2/kap
PE=even&~isk
nr=lambda m:np.linalg.norm(m,2)
print('kernel part (should be +-1): %.10f'%DD[fm,fp])
n0,cE,cO,cR=nr(DD),nr(DD[PE]),nr(DD[np.ix_(odd,odd)]),nr(DD[np.ix_(isk,PE)])
# hops from kernels
kk=[i*d+j for i in ker for j in ker]
inv=np.where(E2>1e-9,1/np.where(E2>1e-9,E2,1),0)
yb=np.zeros((d*d,4)); yb[:]=-inv[:,None]*Tb[:,kk]; y=nr(yb)
tauP=nr(Tb[:,[i*d+j for i in ker for j in range(d)]])
Ty=(Tb@yb).reshape(d,d,4)
n_e=nr(Ty[PE][:,isk].reshape(-1,4)); n_ee=nr(Ty[PE][:,PE].reshape(-1,4)); n_E=nr(Ty[PE].reshape(-1,4))
# three blocks o,z,o': b=(o,z), b'=(z,o').  T_b y_b' + T_b' y_b on kernels
from itertools import product
Kv=list(product(ker,ker,ker)); P1=np.where(odd,-1.,1.)
def ap(b,v):       # v: d,d,d,m ; b=0: sum a_o^* a_z +hc ; b=1: a_z^* a_o' + hc
    r=np.zeros_like(v)
    for s in(0,1):
        X=A[s].T@Pi
        if b==0:
            u=np.einsum('jb,abcm->ajcm',A[s],v,optimize=True); r+=np.einsum('ia,ajcm->ijcm',X,u,optimize=True)
            u=np.einsum('jb,abcm->ajcm',A[s].T,v,optimize=True); r+=np.einsum('ia,ajcm->ijcm',X.T,u,optimize=True)
        else:
            u=np.einsum('kc,abcm->abkm',A[s],v,optimize=True); r+=np.einsum('jb,abkm->ajkm',X,u,optimize=True)
            u=np.einsum('kc,abcm->abkm',A[s].T,v,optimize=True); r+=np.einsum('jb,abkm->ajkm',X.T,u,optimize=True)
    return r
v0=np.zeros((d,d,d,8))
for m,(i,j,k) in enumerate(Kv): v0[i,j,k,m]=1
def yv(b):
    r=ap(b,v0); e=(E[:,None,None]+E[None,:,None]) if b==0 else (E[None,:,None]+E[None,None,:])
    return -r*np.where(e>1e-9,1/np.where(e>1e-9,e,1),0)[...,None]
z3=ap(0,yv(1))+ap(1,yv(0)); ns=nr(z3.reshape(-1,8)); nsE=nr(z3[:,PE].reshape(-1,8))
assert abs(z3[even]).max()<1e-12 and abs(z3[:,odd]).max()<1e-12
out=dict(eo=eo,ge=ge,J0=J0,al=al,kap=kap,I=IL,n0=n0,cE=cE,cO=cO,cR=cR,tauP=tauP,y=y,ns=ns,nsE=nsE,ne=n_e,nee=n_ee,nE=n_E,d2pp=d2pp,delta=dl,ell=ell)
print({k:(round(float(v),6) if not isinstance(v,list) else ['%.5g'%x for x in v]) for k,v in out.items()})
if len(sys.argv)>3 and sys.argv[3]!='-': json.dump(out,open(sys.argv[3],'w'),default=float)
if __name__=='__main__': print('RESULT seven_constants done')
