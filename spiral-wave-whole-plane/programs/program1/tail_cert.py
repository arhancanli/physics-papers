# tail constants: sup over the lines Re mu = -k0, +t1 (|Im mu|<=X by grid, beyond by hand), analyticity of B_M^{-1} in the strip by covering
import numpy as np, sys, os, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *; from ubar import *; from train import ops,Kop
S=sys.argv[1]; k0=.08;t1=.12; M=int(sys.argv[2]); MB=int(sys.argv[3]); Rc=float(sys.argv[4]); d=float(sys.argv[5]); X=60.; sm=1.; t0_=time.time()
ub=Ubar(S); om,k=ub.om,ub.k; a=ub.a; m=np.arange(-MB,MB+1); im=1j*m; Km=1/(1-1j*om*m); n=256; lo=np.abs(m)<=M; a_,b_,e_=ub.p
qv=[np.fft.irfft(np.pad(q,(0,n//2+1-len(q)))*n,n=n) for q in ub.qh]; vv=[np.fft.irfft(np.pad(q/(1-1j*om*np.arange(len(q))),(0,n//2+1-len(q)))*n,n=n) for q in ub.qh]
def mult(x): c=np.fft.fft(x)/n; D=m[:,None]-m[None,:]; return np.where(np.abs(D)<n//2,c[D%n],0)
vec=lambda x:(np.fft.fft(x)/n)[m%n]
# coefficients N_j of f_u(U)+f_v(U)K in powers of 1/r: f_u=(2u-3u^2-(1-2u)... ) computed by polynomial arithmetic
def pm(x,y,J): return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(J+1)]
J=8; w=[qv[j]-(vv[j]+(b_ if j==0 else 0))/a_ for j in range(J+1)]; o1=[(1. if j==0 else 0.)-2*qv[j] for j in range(J+1)]; o=[(1. if j==0 else 0.)-qv[j] for j in range(J+1)]
uu=pm(qv,o,J); fuj=[(x+y)/e_ for x,y in zip(pm(o1,w,J),uu)]; fvj=[-x/a_/e_ for x in uu]
Nj=[mult(fuj[j])+mult(fvj[j])*Km[None,:] for j in range(4)]; print('sup|N_j| bound:',['%.3g'%(np.abs(fuj[j]).max()+np.abs(fvj[j]).max()) for j in range(J+1)],'a_j',['%.3g'%x for x in a[:6]])
Q1=im*vec(qv[0]); Q2=im*Q1; Ph=[im*vec(q) for q in qv[:5]]
B0=k*k*np.diag(im*im)+om*np.diag(im)+Nj[0]; BM=B0[np.ix_(lo,lo)]; U_,sg,Vh=np.linalg.svd(BM); e=U_[:,-1].conj(); e=e/(e@(2*k*Q2[lo])); x=Q1[lo]
F=-np.outer(BM@x,x.conj())/(x.conj()@x).real; BMc=BM+F; F2=-np.outer(e.conj(),e@BMc)/(e@e.conj()).real; BMc=BMc+F2; F0=F+F2; nl=lo.sum(); I=np.eye(nl); iml=im[lo]
print('|e| %.4f |Q\'| %.4f |Q\'\'| %.4f second singular value %.4f |F0| %.1e  |BMc Q\'| %.1e'%(np.linalg.norm(e),np.linalg.norm(x),np.linalg.norm(Q2),sg[-2],np.linalg.norm(F0,2),np.linalg.norm(BMc@x)))
n2=lambda A: np.linalg.norm(A,2); a1,a2=a[1],a[2]
# parts at order r^-j, j=0,1,2 : operators on (R~), neutral terms
def symb(mu):
    B=BMc+np.diag(2*mu*k*iml+mu*mu); Bi=np.linalg.inv(B); ms=1/(1-mu*mu/sm/sm); S_=I-np.outer((2*k*Q2+mu*Q1)[lo],e)*ms; Rt=Bi@S_; D=(mu+k*im)[lo]; 
    Z=np.zeros((len(m),nl),complex); f=lambda diag: (lambda A:(A.__setitem__(lo,diag[:,None]*Rt),A)[1])(Z.copy())
    def f2(A): Y=Z.copy(); Y[lo]=A; return Y
    T0hi=(Nj[0][:,lo]@Rt)[~lo]
    T1=f(2*a1*iml*D+D)+Nj[1][:,lo]@Rt+np.outer(2*(k*im*Ph[1]+a1*im*Ph[0])+Ph[0]+mu*Ph[1],e)*ms
    # order 2: D^2 -> 2 a2 d D + a1^2 d^2 ; a' d -> -a1 d ; D/r -> a1 d ; d^2 ; N2 ; neutral: Phi=sum Ph_j r^-j, 2 D Phi (d_r part -j r^-j-1) + Phi/r + mu Phi
    T2=f(2*a2*iml*D+a1*a1*iml**2-a1*iml+a1*iml+iml**2)+Nj[2][:,lo]@Rt+np.outer(2*(k*im*Ph[2]+a1*im*Ph[1]+a2*im*Ph[0]-Ph[1])+Ph[1]+mu*Ph[2],e)*ms
    dD=iml[:,None]*D[:,None]*Rt
    return dict(b0=n2(Bi),b1=n2(2*D[:,None]*Bi),R=n2(Rt),DR=n2(D[:,None]*Rt),dDR=n2(dD),ddR=n2((iml**2)[:,None]*Rt),dR=n2(iml[:,None]*Rt),T0hi=n2(T0hi),T1lo=n2(T1[lo]),T1hi=n2(T1[~lo]),T2=n2(T2),S=n2(S_),NB=n2((Nj[0][:,lo]@Bi)[~lo]),PR=n2((2*a1*iml+1)[:,None]*Rt),PB=n2((2*a1*iml+1)[:,None]*Bi),P1B=n2(f2(((2*a1*iml+1)*D)[:,None]*Bi)+Nj[1][:,lo]@Bi))
nQ1,nQ2,ne=np.linalg.norm(Q1),np.linalg.norm(Q2),np.linalg.norm(e); nA1=np.linalg.norm(2*(k*im*Ph[1]+a1*im*Ph[0])+Ph[0]); nP1=np.linalg.norm(Ph[1])
def scan(re):
    """every centre c=re+iy covers |mu-c|<=rho: R(mu)-R(c)=B(mu)^-1[S(mu)-S(c)-(2 delta D_c+delta^2)R(c)], |B(mu)^-1|,|P B(mu)^-1| <= g x value at c"""
    out={}; best=dict(T1lo=0,T1hi=0,T0hi=0); y=-X; last=None; cnt=0; gm=1; T1b=0
    while True:
        s=symb(re+1j*y); cnt+=1; rho=min(1.5,.35/s['b1'])
        while True:
            ya=max(0,abs(y)-rho); ms=1/(1-re*re+ya*ya); mu=abs(re)+abs(y)+rho; dms=2*mu*ms*ms; g=1/(1-rho*s['b1']-rho*rho*s['b0']) if rho*s['b1']+rho*rho*s['b0']<1 else 1e9
            dS=(nQ1*ms+(2*k*nQ2+mu*nQ1)*dms)*ne; dR=rho*(dS+2*s['DR'])+rho*rho*s['R']; c0=s['NB']*g*dR; c1=rho*s['PR']+(s['P1B']+rho*s['PB'])*g*dR+rho*ne*(nA1*dms+nP1*(ms+mu*dms))
            if c1<=2. and c0<=.012: break
            rho*=.8
        if last is not None: assert y-last[0]<=last[1]+rho+1e-12
        last=(y,rho); gm=max(gm,g)
        for q,v in s.items():
            if v>out.get(q,(0,0))[0]: out[q]=(v,y)
        best['T1lo']=max(best['T1lo'],s['T1lo']+c1); best['T1hi']=max(best['T1hi'],s['T1hi']+c1); best['T0hi']=max(best['T0hi'],s['T0hi']+c0)
        for q in('R','DR','dDR','ddR','dR','T2'): best[q]=max(best.get(q,0),s[q]*g+(dR*g*s['b0'] if q=='R' else 0))
        if y>=X: break
        y=min(X,y+1.5*rho)
    return out,best,gm,cnt
fin={}
for re in(-k0,t1):
    out,best,gm,cnt=scan(re); print('line Re mu=%+.2f:'%re,' '.join('%s %.3f@%.2f'%(q,v[0],v[1]) for q,v in out.items())); print('   with covering radius: ',' '.join('%s %.4f'%x for x in best.items()),'(Neumann factor %.3f, centres %d) time %.0f'%(gm,cnt,time.time()-t0_),flush=True)
    for q,v in best.items(): fin[q]=max(fin.get(q,0),v)
# covering of the strip
cnt=0; stack=[(.02,y+.1,.1) for y in np.arange(-X,X,.2)]; small=0; r0=2e-4; ok=True
while stack:
    x0,y0,hw=stack.pop(); 
    if abs(x0)+hw<r0/1.5 and abs(y0)+hw<r0/1.5: small+=1; continue
    mu=x0+1j*y0; Bi=np.linalg.inv(BMc+np.diag(2*mu*k*iml+mu*mu)) if mu!=0 else None; cnt+=1
    if Bi is not None:
        D=2*(mu+k*iml); rr=hw*np.sqrt(2)
        if rr*n2(D[:,None]*Bi)+rr*rr*n2(Bi)<.95: continue
    if hw<1e-6: ok=False; break
    stack+=[(x0+sx*hw/2,y0+sy*hw/2,hw/2) for sx in(1,-1) for sy in(1,-1)]
al=1/np.linalg.norm(x); B1n=2*k*M+r0; zp=r0*B1n/sg[-2]; lhs=al-np.linalg.norm(e)*(r0+B1n*zp/(1-zp)); print('covering: ok',ok,'centres',cnt,'small boxes at 0:',small,' disc argument positive: %.3f'%lhs,'time %.0f'%(time.time()-t0_))
j3=sum((np.abs(fuj[j]).max()+np.abs(fvj[j]).max())*Rc**-j for j in range(3,J+1))*fin['R']+sum(abs(a[j])*Rc**-j for j in range(3,9))*2*fin['dDR']+2*abs(a1*a2)*Rc**-3*fin['ddR']+Rc**-3*50
lo_=fin['T1lo']/Rc+fin['T2']/Rc**2+j3; hi=fin['T0hi']+fin['T1hi']/Rc+fin['T2']/Rc**2+j3
print('r>=%g: low output %.4f, high output %.4f, orders>=3 %.1e, total q_T %.4f ; |R| %.3f |DR| %.3f |dR| %.3f'%(Rc,lo_,hi,j3,np.hypot(lo_,hi),fin['R'],fin['DR'],fin['dR'])); print('RESULT tail',ok and lhs>0)
