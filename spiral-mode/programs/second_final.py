"""Final inequality of program 2: all matrix algebra in ball arithmetic (Arb matrices), norms by traces of powers, border vectors from an eigenvalue solver.
python second_final.py MATRIXNAME r LOGS...
Environment, only for a control run that must fail: SHIFT (added to the central diagonal block |alpha|<=8 of the matrix)."""
import sys, os, json, time
import numpy as np, scipy.linalg as sl
from flint import arb, acb, acb_mat, arb_mat, ctx
ctx.prec=64; t0=time.time(); name,radius=sys.argv[1],arb(sys.argv[2]); info=json.load(open(name+'.json')); data=np.load(name+'.npz'); M=data['M'].copy(); dM=data['M1']; n=len(M); q=info['invh']; A=info['A']; mid=A*q
SH=float(os.environ.get('SHIFT','0')); i_=np.arange(n); M[i_[abs(i_-mid)<=8*q],i_[abs(i_-mid)<=8*q]]+=SH
text=''.join(open(f).read() for f in sys.argv[3:]).split('\n')
sup={float(l.split()[2]):arb(l.split()[-1]) for l in text if l.startswith('SUP')}; theta=info['theta']; tf=float(theta)
head='CONST theta %s invh %d A %d S0 '%(theta,q,A); k=[i for i,l in enumerate(text) if l.startswith(head)]; assert len(k)==1; const={}; SS=arb(text[k[0]].split()[-1])
for l in text[k[0]+1:k[0]+7]:
    if not l.startswith('CONST'): break
    w=l.split()[1:]
    for a,b,c in zip(w[0::3],w[1::3],w[2::3]): assert b=='<='; const[a]=arb(c)
S0=SS; assert float(sup[tf])<=float(SS); near=lambda t:[v for a,v in sup.items() if abs(a-t)<1e-9][0]; Splus,Sminus=near(tf+.18),near(tf-.18)
col=[l.split() for l in text if l.startswith('COL')]; iv=sorted((int(c[1])/int(c[2]),(int(c[1])+1)/int(c[2])) for c in col); reach=0.
for lo,hi in iv: assert lo<=reach+1e-12; reach=max(reach,hi)
assert reach==1. and all(c[c.index('ok')+1]=='True' for c in col); W10=max(float(c[c.index('log10W')+1]) for c in col); ang=max(float(c[c.index('arg')+1]) for c in col)
U=lambda x:arb(abs(x).upper()); F=lambda x:float(U(x))
w0=acb(arb('0.878886'),arb('0.127205')); mod=abs(w0)-arb('1e-5'); angle=arb(theta)+w0.arg()-arb('2e-5'); tilt=angle-arb(ang)*arb.pi()/180-arb('1e-3'); K0,KA=const['K0'],const['KA']
quad=8*arb('1.05')*const['2piC0']*K0*(14+arb('30.2')/mod)/tilt.sin()*arb(10)**arb(W10)*arb('1.06')**(1-2*info['na'])/arb('0.06')
cut=const['amass']*S0*K0; harm=arb(info['tail_over_S'])*S0*(1+arb('1e-8')); e0=quad+cut+harm+arb(info['err'])+arb('1e-15'); deriv=1/(mod*angle.sin()); e1=quad/(mod*tilt.sin())+(cut+harm)*deriv+arb(info['err1'])
rem=const['Rem']; hh=S0*KA*(1+arb('1e-8'))+rem; g=lambda j:(acb(1.25,arb(j)/(2*q)).lgamma()-acb(1.75,arb(j)/(2*q)).lgamma()).real.exp()/arb(2).sqrt()
ratio=max(F(g(j)*(-arb('.03')*(A-arb(j)/q)).exp()/KA.sqrt()) for j in range(mid+1))*(1+1e-12); tail=(Splus**2+Sminus**2)*(KA*ratio)**2*(1+arb('1e-7'))/(1-hh); cross=S0*(K0*KA).sqrt()*(1+arb('1e-8')); mixed=(2*cross*rem+rem*rem)/(1-hh)
size=e0+radius*e1+radius**2*S0*K0*deriv**2+rem+mixed
def mat(X): X=np.atleast_2d(X); return acb_mat(X.shape[0],X.shape[1],[complex(v) for v in X.ravel()])
def frob(Y): return U(sum([abs(v)**2 for v in Y.entries()],arb(0)).sqrt())
def norm(X):       # ||X||^2 = ||Y|| <= ||Y^4||_F^(1/4), Y = X^* X
    Y=X.conjugate().transpose()*X if hasattr(X,'conjugate') else X.H*X
    for _ in range(2): Y=Y*Y
    return U(frob(Y)**(arb(1)/8))
B=np.eye(n)-M; ev,L_,R_=sl.eig(M,left=True,right=True); j=np.argmin(abs(ev-1)); print('eigenvalue nearest to 1: %.3e; second nearest %.4f'%(abs(ev[j]-1),np.sort(abs(ev-1))[1]),flush=True); v=R_[:,j]/np.linalg.norm(R_[:,j]); uu=L_[:,j]/np.linalg.norm(L_[:,j])
bb=np.block([[B,uu[:,None]],[v.conj()[None,:],np.zeros((1,1))]]); inv=np.linalg.inv(bb)

Bb=mat(bb); 
for a in range(n):       # exact diagonal 1 - M_aa instead of its rounded value
    Bb[a,a]=acb(1)-acb(complex(M[a,a]))
Er=Bb*mat(inv)
for a in range(n+1): Er[a,a]=Er[a,a]-1
eps=frob(Er); assert eps<arb('1e-6'); print('residual %.2e, %.0f s'%(F(eps),time.time()-t0),flush=True)
Rm=inv[:n,:n]; x=inv[:n,n]; y=inv[n,:n]; c=inv[n,n]; w=np.exp(-.15*(A-abs(np.arange(-mid,mid+1))/q)); R1=Rm.copy(); R1[i_,i_]-=1; rnd=arb('1e-14')*frob(mat(inv))
nR=norm(mat(R1)); nRw=norm(mat(R1*w)); nwR=norm(mat(w[:,None]*R1)); nwRw=norm(mat(w[:,None]*R1*w)); vecn=lambda a:frob(mat(a)); full=1+nR+vecn(x)+vecn(y)+arb(abs(c)); dI=U(full*eps/(1-eps))+rnd
N=arb_mat([[1+nR+dI,1+nRw+dI],[1+nwR+dI,1+nwRw+dI]]); left=[vecn(y)+dI,vecn(y*w)+dI]; right=[vecn(x)+dI,vecn(x*w)+dI]; nD=norm(mat(dM)); print('norms done %.0f s'%(time.time()-t0),flush=True)
slope=mat(y[None,:])*mat(dM)*mat(x[:,None]); lower=arb(abs(slope[0,0]).lower())-dI*nD*(left[0]+right[0]+dI)
P=arb_mat([[radius*nD+size,0],[0,tail]]); Q=N*P; Id=arb_mat([[1,0],[0,1]]); det=(1-Q[0,0])*(1-Q[1,1])-Q[0,1]*Q[1,0]; assert Q[0,0]<1 and Q[1,1]<1 and det>0; inverse=arb_mat([[1-Q[1,1],Q[0,1]],[Q[1,0],1-Q[0,0]]])*(1/det)
l=arb_mat([left]); r_=arb_mat([[right[0]],[right[1]]]); high=(l*P*Q*inverse*r_)[0,0]; linear=left[0]*size*right[0]+left[1]*tail*right[1]; total=arb(abs(c))+dI+linear+high; good=bool(total<radius*lower)
print('theta %s 1/%d A %d na %d: matrix error %.3e (quadrature %.1e, a>2.1 %.1e, harmonics %.1e, rounding %.1e), trapezoid %.2e, all %.3e ; tail %.4f'%(theta,q,A,info['na'],F(e0),F(quad),F(cut),F(harm),info['err'],F(rem),F(size),F(tail)))
root=complex(.878886,.127205)-c/complex(y@dM@x); print('norms',[ '%.4f'%F(N[a,b]) for a in (0,1) for b in (0,1)],"||M'|| %.4f, |c| %.3e, slope >= %.6f, linear %.3e, higher %.3e ; numerical root %.11f %+.11f i ; distance <= %.3e"%(F(nD),abs(c),float(lower.lower()),F(linear),F(high),root.real,root.imag,F(total/lower)))
print('RESULT second program, modes in |omega-omega0| <= %s: exactly one: %.4e < %.4e : %s   (%.0f s)'%(sys.argv[2],F(total),float((radius*lower).lower()),'OK' if good else 'FAIL',time.time()-t0)); sys.exit(0 if good else 1)
