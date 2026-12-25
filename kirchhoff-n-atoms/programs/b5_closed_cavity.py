"""Program B5, closed cavity.  A: three-level atoms without inversion symmetry, exact dynamics: the order N^(-1/2) is reached.  B: reduced Gibbs state of N atoms and light.
C: atoms in the same periodic box as the light: the light returns.  D: photon number and electric energy against Planck.  E: two modes absorbed by the same atoms are correlated."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import numpy as np
from math import comb
def E(w,b): w=np.abs(w); return np.where(w*b<1e-9,1/b,(w/2)/np.tanh(np.maximum(b*w,1e-12)/2))
def fun(K,F):
    y,V=np.linalg.eigh(K); return (V*F(y))@V.T
# ---------- A: atoms WITHOUT inversion symmetry (three levels), beta=40 (ground state up to 1e-17), beyond chi=1
def testA():
    w=1.;E1,E2=1.,1.7;g1,g2,g12=.7,.4,.6;nph=34
    chi=2*(g1*g1/E1+g2*g2/E2)/w;kap=(1+chi**.5)**2;eps=1+chi
    Gn=np.linalg.norm(np.array([[0,g1,g2],[g1,0,g12],[g2,g12,0]]),2)
    ek=(kap*eps/2)**.5+kap*Gn/w; a=Gn*ek
    print('A: chi=%.3f kappa=%.2f a=%.2f  third cumulant <GGG>=%.3f'%(chi,kap,a,2*g1*g2*g12))
    ph=np.zeros((nph,nph))
    for n in range(nph-1): ph[n,n+1]=ph[n+1,n]=((n+1)/2)**.5
    def run(N,M,ts,init):
        st=[(i,j) for i in range(M+1) for j in range(M+1-i)]; ix={s:k for k,s in enumerate(st)}
        P=np.zeros((len(st),)*2)
        for (i,j),k in ix.items():
            r=(1-(i+j)/N)**.5 if N else 1.
            if (i+1,j) in ix: P[ix[i+1,j],k]+=g1*(i+1)**.5*r
            if (i,j+1) in ix: P[ix[i,j+1],k]+=g2*(j+1)**.5*r
            if N and i>0: P[ix[i-1,j+1],k]+=g12*(i*(j+1))**.5/N**.5
        P=np.triu(P)+np.triu(P,1).T if False else P
        # fill hermitian part: raising terms above give one triangle, add transpose
        P=P+P.T
        dg=w*np.arange(nph)[:,None]+np.array([E1*i+E2*j for i,j in st])[None,:]
        P2=P@P/(2*w)
        H=lambda X: dg*X+ph@(X@P)+X@P2
        psi=np.zeros((nph,len(st)),complex); psi[:,ix[0,0]]=init
        nrm=dg.max()+ (2*nph)**.5*np.abs(np.linalg.eigvalsh(P)).max()+np.abs(P2).sum(1).max()
        out=[];t=0
        for T in ts:
            n=int(np.ceil((T-t)*nrm/2.5)); h=(T-t)/n
            for _ in range(n):
                term=psi; 
                for k in range(1,19): term=-1j*h/k*H(term); psi=psi+term
            t=T; out.append((psi@psi.conj().T, float((abs(psi[-3:])**2).sum()), float(sum(abs(psi[:,ix[s]])**2 for s in st if s[0]+s[1]>=M-1).sum()) if (not N or M<N) else 0.)); guard.mem()
        return out
    init=np.zeros(nph);init[1]=1.;c3=24.
    ts=[.5,1,2,4,7]
    ref=run(0,26,ts,init)
    # check of T_t against cos(sqrt K t)
    c=np.array([g1*(2*E1*w)**.5,g2*(2*E2*w)**.5]);K=np.diag([w*w,E1**2,E2**2]);K[0,1:]=c;K[1:,0]=c;K[1:,1:]+=np.outer(c,c)/w**2
    x0=np.array([3/(2*w),1/(2*E1),1/(2*E2)]);p0=np.array([3*w/2,E1/2,E2/2])
    er=0
    for T,(r,t1,t2) in zip(ts,ref):
        C=fun(K,lambda y:np.cos(y**.5*T));S=fun(K,lambda y:np.sin(y**.5*T)/y**.5)
        er=max(er,abs((C@np.diag(x0)@C+S@np.diag(p0)@S)[0,0]-np.trace(ph@ph@r).real/w))
    print('   T_t in Fock space against cos(sqrt(K)t): max error of <x^2> %.1e ; tails %.0e %.0e'%(er,max(z[1] for z in ref),max(z[2] for z in ref)))
    for N in(4,8,16,32):
        o=run(N,min(N,26),ts,init)
        d=[np.abs(np.linalg.eigvalsh(z[0]-y[0])).sum() for z,y in zip(o,ref)]
        print('   N=%3d dist'%N,' '.join('%.4f'%z for z in d),'| sqrt(N)*dist',' '.join('%.3f'%(z*N**.5) for z in d),'| mean field*sqrt(N)',' '.join('%.3f'%(np.trace(ph@z[0]).real*N**.5) for z in o),
              '| max dist/bound %.1e'%max(z/(10*(c3/N)**.5*(1+2*a*T)**4) for z,T in zip(d,ts)))
# ---------- B: reduced Gibbs state of H_N against g(K)_FF, f(K)_FF at chi>1 (coupled equilibrium, no phase transition)
def testB():
    w=.8;D=1.;b=1.5;g=1.3
    th=np.tanh(b*D/2);chi=2*g*g*th/(w*D);J=g*g*th
    c=(2*D*J*w)**.5;K=np.array([[w*w,c],[c,D*D+c*c/w**2]])
    y,V=np.linalg.eigh(K);p2=float((V[0]**2*E(y**.5,b)).sum());x2=float((V[0]**2*E(y**.5,b)/y).sum()*w*w)
    e0=float(E(w,b));print('B: chi=%.2f  Gaussian limit p2/Planck %.4f  w2x2/Planck %.4f  (bounds %.4f..1, 1..%.4f)'%(chi,p2/e0,x2/e0,float(E(w/(1+chi)**.5,b))/e0,(1+chi)*float(E(w/(1+chi)**.5,b))/e0))
    nph=44;ph=np.zeros((nph,nph));pi=np.zeros((nph,nph))
    for n in range(nph-1): ph[n,n+1]=ph[n+1,n]=((n+1)/2)**.5;pi[n+1,n]=((n+1)/2)**.5;pi[n,n+1]=-pi[n+1,n]
    pp=-(pi@pi);xx=ph@ph
    for N in(2,4,8,16):
        Z=X=Q=0.;shift=None
        for twoJ in range(N%2,N+1,2):
            j=twoJ/2;mult=comb(N,int(N/2-j))-(comb(N,int(N/2-j)-1) if N/2-j>=1 else 0)
            m=np.arange(-j,j+1);Jx=np.zeros((len(m),)*2)
            for i in range(len(m)-1): Jx[i,i+1]=Jx[i+1,i]=.5*(j*(j+1)-m[i]*(m[i]+1))**.5
            P=2*g/N**.5*Jx
            H=np.kron(np.diag(w*np.arange(nph)),np.eye(len(m)))+np.kron(np.eye(nph),np.diag(D*m)+P@P/(2*w))+np.kron(ph,P)
            e,U=np.linalg.eigh(H);we=mult*np.exp(-b*(e+D*N/2))
            U=U.reshape(nph,len(m),-1)
            r=np.einsum('ask,k,bsk->ab',U,we,U,optimize=True)
            Z+=np.trace(r);X+=np.trace(r@xx);Q+=np.trace(r@pp);guard.mem()
        print('   N=%2d Gibbs state of H_N: p2/Planck %.4f  w2x2/Planck %.4f'%(N,w*Q/Z/e0,w*X/Z/e0))
# ---------- C: moving atoms, one line; continuum of momenta against momenta quantised by the SAME box
def lines(k,nu0,m,b,l,cont,n=700):
    s=k*(1/(b*m))**.5;R=k*k/(2*m);up=1/(1+np.exp(-b*nu0));res=[]
    if cont: q=np.linspace(-7,7,n)*s;W=np.exp(-q**2/2/s**2);W/=W.sum()
    else:
        dp=2*np.pi/l;j=np.arange(-int(7*(m/b)**.5/dp)-1,int(7*(m/b)**.5/dp)+2);q=k*dp*j/m;W=np.exp(-b*(dp*j)**2/(2*m));W/=W.sum()
    nu=np.concatenate([nu0+R+q,-nu0+R+q]);S=np.concatenate([W*up,W*(1-up)])   # unit <d^2>
    return nu,S
def netw(nu,S,b,w,chi):
    J=(1-np.exp(-b*nu))*S; pos=np.abs(nu)>1e-9
    # odd extension: J_sym on nu>0 = (J(nu)-J(-nu))/2 collected on |nu| (each S point already obeys detailed balance jointly)
    v=np.abs(nu[pos]);jj=np.sign(nu[pos])*J[pos]/2
    ok=jj>0;v,jj=v[ok],jj[ok]
    sc=chi*w/(2*(jj/v).sum());jj=jj*sc
    c=(2*v*jj*w)**.5;K=np.diag(np.concatenate([[w*w],v*v]));K[0,1:]=c;K[1:,0]=c;K[1:,1:]+=np.outer(c,c)/w**2
    y,V=np.linalg.eigh(K);guard.mem();return y,V[0]**2,2*(v*jj).sum()
def testC():
    b=.25;m=50.;l=2*np.pi;k=w=1.;chi=.25;nu0=1.25
    tr=m*l*l/(2*np.pi);print('C: atoms in the SAME periodic box as the light: revival time of the memory kernel m l^2/(2 pi) = %.1f'%tr)
    for cont in(True,False):
        nu,S=lines(k,nu0,m,b,l,cont);y,M,F=netw(nu,S,b,w,chi);ny=y**.5
        c=lambda t:abs((S*np.exp(-1j*nu*t)).sum())
        T=np.linspace(0,1.0*tr,3000);R=np.array([(M*np.cos(ny*t)).sum() for t in T]);
        TT=np.random.default_rng(1).uniform(20*tr,2000*tr,4000);R2=np.array([(M*np.cos(ny*t)).sum() for t in TT])
        print('   %-22s |C(tr)|/C(0)=%.4f  max|R\'| on [0.4,0.6]tr %.4f  [0.95,1]tr %.4f'%('continuous momenta' if cont else 'momenta in (2pi/l)Z',c(tr),abs(R[(T>.4*tr)&(T<.6*tr)]).max(),abs(R[T>.95*tr]).max()),
          '' if cont else ' late times (20-2000 tr): rms %.4f = sqrt(sum M^2/2) %.4f, max %.3f'%((R2**2).mean()**.5,((M**2).sum()/2)**.5,abs(R2).max()))
    print('D: thermal part alone (photon number) and true electric field, moving atoms with one line')
    for bw,chi,nu0 in((.25,.05,1.25),(2,.05,1.25),(6,.05,1.25),(10,.05,1.25),(10,.05,3.),(2,.05,12.),(2,.05,50.)):
        b=bw;m=50*4*b if nu0<5 else 200.*b   # Doppler width about .28 or less
        nu,S=lines(1.,nu0,16/b if b>2 else 50.,b,l,True);y,M,F=netw(nu,S,b,1.,chi);ny=y**.5;e0=float(E(1.,b))
        p2=(M*E(ny,b)).sum();x2=(M*E(ny,b)/y).sum();en=(p2+x2)/2;nb=1/(np.exp(b)-1);n=en-.5
        e2=(M*y*E(ny,b)).sum();G=1+F  # F=int nu J dnu, w=1
        up=G**.5*float(E(G**.25,b));eps=(M/y).sum()
        print('   beta*w=%5.2f line %5.2f eps-1=%.4f mean w^2 %.4f: energy/Planck-1 = %.2e (bound %.2e) | photon number/Bose = %.4g (bound 1+%.3g) | electric energy/Planck %.4f in [1, %.4f]; eps=%.3f'%(b,nu0,eps-1,(M*y).sum(),en/e0-1,(eps-1)/2,n/nb,(eps-1)*(np.exp(b)+1)/4,e2/e0,up/e0,eps),'OK' if e0-1e-9<=e2<=up+1e-9 and abs(n/nb-1)<=(eps-1)*(np.exp(b)+1)/4+1e-9 else 'BAD')
def testE():
    b=1.;W=np.array([1.,1.3]);v=(np.arange(300)+.5)*.03
    A=np.array([[1.,.7],[.7,1.]])
    j=.35*v*np.exp(-v)*.03   # J(nu) d nu = A*j
    L=np.linalg.cholesky(A);c=np.concatenate([np.sqrt(2*v*j)*(W**.5)[:,None]*L[:,[0]],np.sqrt(2*v*j)*(W**.5)[:,None]*L[:,[1]]],1)
    vv=np.concatenate([v,v]);K=np.zeros((602,602));K[:2,:2]=np.diag(W**2);K[:2,2:]=c;K[2:,:2]=c.T;K[2:,2:]=np.diag(vv**2)+c.T@np.diag(1/W**2)@c
    g=fun(K,lambda y:E(y**.5,b)/y)[:2,:2];f=fun(K,lambda y:E(y**.5,b))[:2,:2]
    print('E: two modes absorbed by the same atoms: correlation of x1,x2 in the final state %.4f, of p1,p2 %.4f (product of Planck states would give 0)'%(g[0,1]/(g[0,0]*g[1,1])**.5,f[0,1]/(f[0,0]*f[1,1])**.5))
testA();testB();testC();testE()
print('peak memory MB %.0f'%guard.peak()); print('RESULT done')
