"""Final inequality of program 1: exactly one mode in |omega-omega0| <= r, and the energy share of the leading waves.
python final.py MATRIXNAME r LOGS...      (LOGS: outputs of bounds.py, parts S, C, E)
Environment, only for control runs that must fail: FACTOR (matrix multiplied by this number), EXTRA (added to the matrix error), MIRROR=1 (shape: vector reversed).
Matrix products and Cholesky factorisations in double precision with a priori bounds (Higham, Accuracy and Stability, 3.5, 10.3; Rump 2006), scalars in ball arithmetic."""
import sys, os, json
import numpy as np
from flint import arb, acb, ctx
ctx.prec=80; u=2.**-53
name,rs=sys.argv[1],sys.argv[2]; meta=json.load(open(name+'.json')); f=np.load(name+'.npz'); FACTOR=float(os.environ.get('FACTOR','1')); EXTRA=float(os.environ.get('EXTRA','0')); MIRROR=os.environ.get('MIRROR')
S={};C={};cols=[];ok=0
for fn in sys.argv[3:]:
    use=False
    for l in open(fn):
        w=l.split()
        if l.startswith('SUP'): S[round(float(w[2]),6)]=arb(w[-1])
        elif l.startswith('CONST theta'): use=(float(w[2])==float(meta['theta']) and int(w[4])==meta['invh'] and int(w[6])==meta['A']); S0used=arb(w[8]) if use else None
        elif l.startswith('CONST') and use:
            for k,v in zip(w[1:-1],w[2:]):
                if k!='<=' and v=='<=': C[k]=arb(w[w.index(k,1)+2]); 
            if use: C['S0used']=S0used
        elif l.startswith('COL'): d=dict(zip(w[3::2],w[4::2])); assert d['ok']=='True'; cols.append((int(w[1])/int(w[2]),(int(w[1])+1)/int(w[2]),float(d['log10W']),float(d['arg'])))
cols.sort(); assert cols[0][0]==0 and cols[-1][1]==1 and all(a[1]>=b[0]-1e-12 for a,b in zip(cols[:-1],cols[1:])),'covering of the ellipse has a hole'
lg=arb(max(c[2] for c in cols)); phi=arb(max(c[3] for c in cols))*arb.pi()/180
th=arb(meta['theta']); tf=float(meta['theta']); A=meta['A']; ih=meta['invh']; na=meta['na']; r=arb(rs); om=acb(arb(meta['om'][0]),arb(meta['om'][1])); aw=abs(om)-arb('1e-5'); Th=th+om.arg()-arb('2e-5')
S0=S[round(tf,6)]; Sp=S[round(tf+.18,6)]; Sm=S[round(tf-.18,6)]; assert float(S0)<=float(C['S0used']) and A<=64; K0,KA,mass=C['K0'],C['KA'],C['2piC0']
up=lambda x:arb(x.upper()); show=lambda x:'%.4e'%(float(up(x))*(1+1e-9))
rho=arb('1.06'); SC=2*(7+20*arb('.755')/aw)/(Th-phi-arb('1e-3')).sin(); gauss=8/(rho-1)*rho**(1-2*na)*arb('1.05')*mass*K0*SC*arb(10)**lg
atail=C['amass']*S0*K0; ltail=arb(meta['tail_over_S'])*S0; ES=arb(meta['err'])+arb(EXTRA); per=arb('1e-8')   # per: periodised weights
EM=gauss+atail+ltail*(1+per)+ES+4*arb(u); s1=1/(aw*Th.sin()); EM1=gauss/(aw*(Th-phi-arb('1e-3')).sin())+(atail+ltail*(1+per))*s1+arb(meta['err1'])
Rny=C['Rem']; HH=S0*KA*(1+per)+Rny; Kq=lambda k:abs(acb(arb(5)/4,arb(k)/(2*ih)).gamma()/acb(arb(7)/4,arb(k)/(2*ih)).gamma())**2/2
kap=arb(max(float(up((Kq(k)/KA).sqrt()*(-arb('.03')*(A-arb(k)/ih)).exp())) for k in range(A*ih+1))*(1+1e-12)); X=((Sp**2+Sm**2).sqrt()*KA*kap)*(1+per); tp=X*X/(1-HH); LH=S0*(K0*KA).sqrt()*(1+per); mix=(2*LH*Rny+Rny**2)/(1-HH)
Eps=EM+r*EM1+r*r/2*2*S0*s1**2*K0+Rny+mix
# --- linear algebra
M=f['M']*FACTOR; M1=f['M1']; n=len(M); al=np.arange(-A*ih,A*ih+1)/ih; fro=lambda X:float(np.sqrt((np.abs(X)**2).sum()))*(1+1e-10)
gam=lambda k:k*u/(1-k*u)
def norm(X):          # verified upper bound of the 2-norm: Cholesky factorisation of c^2 - X^T X (real form)
    X=np.atleast_2d(X); X=X if X.shape[0]>=X.shape[1] else X.conj().T; Y=np.block([[X.real,-X.imag],[X.imag,X.real]]); m=Y.shape[1]; Z=Y.T@Y; e=np.sqrt(np.linalg.eigvalsh(Z)[-1]); c2=(e*e)*(1+1e-6)+1e-24
    T=c2*np.eye(m)-Z; np.linalg.cholesky(T); add=gam(Y.shape[0]+3)*2*fro(X)**2*1.0001+gam(m+3)*1.01*float(np.trace(T))+4*u*(c2+float(np.abs(np.diag(Z)).max()))
    return arb(float(np.sqrt(c2+add))*(1+1e-12))
B0=np.eye(n)-M; Us,s,Vh=np.linalg.svd(B0); uv=Us[:,-1]; vv=Vh[-1].conj(); BB=np.zeros((n+1,n+1),complex); BB[:n,:n]=B0; BB[:n,n]=uv; BB[n,:n]=vv.conj(); I_=np.linalg.inv(BB)
res=arb(fro(BB@I_-np.eye(n+1)))+arb(4*gam(2*n+8)*fro(BB)*fro(I_)); assert res<1e-6; Ri=arb(fro(I_)); dI=norm(I_)*res/(1-res)      # ||true inverse - I_||
R=I_[:n,:n]; x=I_[:n,n]; y=I_[n,:n]; g0=I_[n,n]; de=np.exp(-.15*(A-np.abs(al))); slack=dI+arb(1e-13)*Ri      # slack: rounding of the products with de (relative 1e-15)
W=[[norm(R)+slack,norm(R*de)+slack],[norm(de[:,None]*R)+slack,norm(de[:,None]*R*de)+slack]]; ly=[norm(y[:,None])+slack,norm((y*de)[:,None])+slack]; lx=[norm(x[:,None])+slack,norm((de*x)[:,None])+slack]
d=y@M1@x; dlow=arb(float(abs(d)))-arb(4*gam(2*n+8))*arb(float(np.abs(y)@np.abs(M1)@np.abs(x)))*2-2*dI*norm(M1)*(lx[0]+ly[0]); nM1=norm(M1)
def perturb(size):    # Neumann series of the bordered inverse for |omega-omega0| <= size: matrix Q = W P and (1-Q)^{-1}
    P=[size*nM1+Eps,tp]; Q=[[W[i][j]*P[j] for j in (0,1)] for i in (0,1)]; det=(1-Q[0][0])*(1-Q[1][1])-Q[0][1]*Q[1][0]; assert Q[0][0]<1 and Q[1][1]<1 and det>0
    return P,Q,[[(1-Q[1][1])/det,Q[0][1]/det],[Q[1][0]/det,(1-Q[0][0])/det]]
P,Q,V=perturb(r); lin=ly[0]*Eps*lx[0]+ly[1]*tp*lx[1]; high=arb(0)
for i in (0,1):
    for j in (0,1):
        for k in (0,1): high+=ly[i]*P[i]*Q[i][j]*V[j][k]*lx[k]
g0b=arb(float(abs(g0)))*(1+arb(1e-15))+slack; tot=g0b+lin+high; rho2=(Q[0][0]+Q[1][1]+((Q[0][0]-Q[1][1])**2+4*Q[0][1]*Q[1][0]).sqrt())/2
print('matrix',meta['A'],'1/%d'%ih,'na',na,'theta',meta['theta'],'| Gauss',show(gauss),'a>2.1',show(atail),'harmonics',show(ltail),'rounding',show(ES),'-> matrix error',show(EM),'| derivative',show(EM1))
print('trapezoid in alpha',show(Rny),'mixed',show(mix),'Eps',show(Eps),'| ||M_HH||',show(HH),'kappa',show(kap),"||T'||",show(tp))
print('||R||',show(W[0][0]),'||R De||',show(W[0][1]),'||De R||',show(W[1][0]),'||De R De||',show(W[1][1]),'|De x|',show(lx[1]),'|De y|',show(ly[1]),"||M'||",show(nM1),'spectral radius',show(rho2),'residual',show(res))
print('|g0|',show(g0b),'|d| >=',float(dlow.lower()),'linear',show(lin),'higher',show(high)); good=bool(tot<r*dlow)
w_=complex(float(om.real.mid()),float(om.imag.mid()))-g0/d; zz=tot/dlow; print('numerical root %.11f %+.11f i ; |omega*-omega0| <= %s'%(w_.real,w_.imag,show(zz)))
print('RESULT modes in |omega-omega0| <= %s: exactly one: %s < %s : %s'%(rs,show(tot),show(r*dlow),'OK' if good else 'FAIL'))
if not good: sys.exit(1)
# --- shape
P,Q,V=perturb(zz); vec=lambda t:sum([Q[t][j]*V[j][k]*lx[k] for j in (0,1) for k in (0,1)],arb(0)); dL=vec(0)+slack; dD=lx[1]+vec(1); aH=(X*dD+Rny*(lx[0]+dL))/(1-HH); h=arb(1)/ih; nx=arb(fro(x)); dd=arb('.49')
snh=(arb.pi()*dd/h).sinh(); card=arb(2).sqrt()*C['normE']/(1-C['Delta'])/snh*h.sqrt()*(nx+dL+aH); er=h.sqrt()*(dL*dL+aH*aH).sqrt()+card
xv=x[::-1] if MIRROR else x; J=A*ih; xr=[arb(float(v))*(-1)**(j-J) for j,v in enumerate(xv.real)]; xi=[arb(float(v))*(-1)**(j-J) for j,v in enumerate(xv.imag)]
GN=[arb.legendre_p_root(20,k,True) for k in range(20)]; c=arb(1)/8; rr=arb(4); b=c*(rr-1/rr)/2; ctx.prec=100
def energy(lo,hi):    # integral of e^{2 theta alpha}|cardinal series|^2: 20-point Gauss on panels of length 1/4
    tot_=arb(0)
    for p in range(4*lo,4*hi):
        m=(arb(p)+arb(1)/2)/4
        for t,wt in GN:
            a_=m+c*t; v=a_*ih; sr=arb(0); si=arb(0)
            for j in range(2*J+1): q_=1/(v-(j-J)); sr+=xr[j]*q_; si+=xi[j]*q_
            tot_+=wt*c*(2*th*a_).exp()*(sr*sr+si*si)*((arb.pi()*v).sin()/arb.pi())**2
        z=2*arb.pi()*b/h; sup=nx**2*z.sinh()/z*(2*th*(m+c*(rr+1/rr)/2)).exp(); e=arb(64)/15*sup*rr**(-40)*rr*rr/(1-rr**-2)*c; tot_+=arb(0,e.upper())
    return tot_
lead=energy(-20,0); core=energy(0,12); top=(up(lead).sqrt()+er)**2+(-40*th).exp()*(h.sqrt()*nx+er)**2; cr=arb(core.lower()).sqrt()-er*(12*th).exp(); assert cr>0; bot=cr**2; share=top/(top+bot)
band=energy(2,12); bb=(arb(band.lower()).sqrt()-er*(12*th).exp())**2
print('shape: vector error (nodes inside) %s (outside) %s cardinal %s ; leading energy %s, trailing 0<alpha<12 %s ; numerical share of leading waves %.6f'%(show(dL),show(aH),show(card),show(lead),show(core),float(lead/(lead+core))),'; leading/(2<alpha<12) <=',show(top/bb))
print('RESULT energy share of the leading waves <= %.6f %s'%(float(up(share))*(1+1e-12),'OK' if share<arb('0.0099') else 'FAIL')); np.savez(name+'_vector.npz',x=x,alpha=al,theta=tf,d=d)
