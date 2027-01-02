# Upper half of the argument with operators in continuous time (floating point). (1) the norm of the bond operator of Lemma 2 is P^2; (2) two vertices joined by two bonds, flux 2f between them, M = 1, 2:
# the mean of the pair functionals of all orders in w against the determinant (Lemma 4 without marked bonds).
import numpy as np, itertools, resource
from math import log, exp, tanh, sqrt, factorial as fac
bad=0
def say(ok,txt):
    global bad; bad+=(not ok); print(('PASS ' if ok else 'FAIL ')+txt,flush=True)
nm=160; Kp=np.zeros((nm,nm))
for k in range(nm-1): Kp[k+1,k]=sqrt((k+1)*(k+2))
ev,U=np.linalg.eigh(1j*(Kp-Kp.T)); res=[]
for tt in (.1,.3,.5,.8):
    th=np.arcsinh(tt); O=((U*np.exp(-1j*th*ev))@U.conj().T).real; P=1+tt*tt; tn=tanh(th)
    q=np.ones(nm); q[0]=2**-.5; chi=np.ones(nm)
    for k in range(1,nm): chi[k]=chi[k-1]*tn*Kp[k,k-1]/k
    al=1-2**-.5; sg=(-1.)**np.arange(nm); a=chi.copy(); b=chi*sg; a[0]-=al; b[0]-=al
    N=P*(q[:,None]*O*q[None,:])+np.outer(a,b); res.append(np.linalg.norm(N[:60,:60],2)/P**2-1)
say(max(abs(x) for x in res)<1e-8,'norm of the bond operator: |N|/P^2 - 1 for tt = .1,.3,.5,.8: '+' '.join('%.1e'%x for x in res))
def spin(M):
    sm=np.array([[0,0],[1.,0]]); S=np.zeros((2**M,2**M))
    for i in range(M): S+=np.kron(np.kron(np.eye(2**i),sm),np.eye(2**(M-1-i)))
    return S
def bexpm(A):
    s=max(0,int(np.ceil(np.log2(np.abs(A).sum(-1).max()+1e-9)))+2); A=A/2**s; E=np.broadcast_to(np.eye(A.shape[-1]),A.shape).astype(complex); T=E
    for k in range(1,13): T=T@A/k; E=E+T
    for _ in range(s): E=E@E
    return E
def kappa(M):
    s=M/2; m=np.arange(s,-s-1,-1); n=len(m); Sm=np.zeros((n,n))
    for i in range(n-1): Sm[i+1,i]=sqrt(s*(s+1)-m[i]*(m[i]-1))
    return np.linalg.eigvalsh(.5*(np.kron(Sm,Sm.T)+np.kron(Sm.T,Sm)))[-1]
def moments(M,b,lam,f,c,K=5,nf=12):
    S=spin(M); d=S.shape[0]; I=np.eye(d); Sx=np.kron(S,I); Sy=np.kron(I,S); ph=[np.exp(1j*f),1.]
    H=sum(-lam/2*c[l]*(ph[l]*Sx.T@Sy+np.conj(ph[l])*Sx@Sy.T) for l in (0,1))
    w=np.exp(2j*np.pi*np.arange(nf)/nf); r=1.2/sqrt(b); out=np.zeros((nf,nf,nf),complex)
    for i in range(nf):
        g1,g2=np.meshgrid(w,w,indexing='ij'); A=-b*H+sqrt(b)*r*(w[i]*Sx+g1[...,None,None]*Sx.T+g2[...,None,None]*Sy+Sy.T)
        out[i]=np.trace(bexpm(A.reshape(-1,d*d,d*d)),axis1=-2,axis2=-1).reshape(nf,nf)
    F=np.fft.fftn(out)/nf**3
    return np.array([[F[i,i,j].real*fac(i)**2*fac(j)**2/r**(2*i+2*j) for j in range(K)] for i in range(K)])
def c2(M,b,lam,f):
    cs=[(0,.5),(1,.25),(-1,.25)]; Z0=0; ms=[]
    for (c1,p1),(c2_,p2) in itertools.product(cs,cs):
        Z0+=p1*p2*moments(M,b,lam,0.,(c1,c2_),1)[0,0]**2; ms.append((p1*p2,moments(M,b,lam,f,(c1,c2_))))
    ZA=sum(p*m[0,0]**2 for p,m in ms); ph=[sum(p*m[1,0]**2 for p,m in ms)/ZA,sum(p*m[0,1]**2 for p,m in ms)/ZA]
    off=np.exp(2j*f)+1; D=np.array([[2,-off],[-np.conj(off),2]]); cst=8/lam**2+4*b*kappa(M)/lam; o=abs(off); R=[]
    for W in ([2-o,2-o],[.2*(2-o),2-o*o/(2-.2*(2-o))]):
        for rho in (.5,.95):
            w=rho*np.array(W)/cst; L=log(sum(p*w[0]**i*w[1]**j/(fac(i)*fac(j))**2*m[i,j]**2 for p,m in ms for i in range(5) for j in range(5))/Z0)
            s=np.sqrt(w); X=cst*(s[:,None]*np.linalg.inv(D)*s[None,:]); G=lambda y:-np.linalg.slogdet(np.eye(2)-y*X)[1]
            lo,hi=0.,1.
            for _ in range(40): md=(lo+hi)/2; lo,hi=(lo,md) if L<=G(md) else (md,hi)
            R.append((L-G(1),L,hi,(L-log(ZA/Z0)-w@np.array(ph))/(w@w)))
    return R
R=[r for M,b,f in itertools.product((1,2),(.3,1.,2.),(.2,.7,1.4)) for r in c2(M,b,2.,f)]
say(max(r[0] for r in R)<=1e-9,'two vertices: largest value of log F_A[prod Y] - log Z(0) + log det(1-X), %d cases (must be <= 0): %.5f'%(len(R),max(r[0] for r in R)))
say(max(r[1] for r in R)>0,'control, must fail: determinant left out: %.5f > 0'%max(r[1] for r in R))
fr=max(r[2] for r in R); print('     smallest fraction of the constant c_* that is enough in all cases: %.4f (two vertices: the test is not sharp); below it the inequality fails'%fr)
print('RESULT: '+('all passed' if not bad else 'FAILED'),' peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
