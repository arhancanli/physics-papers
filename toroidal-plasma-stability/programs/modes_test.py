# Floating point: global fixed-boundary modes for toroidal number n, own discretisation: straight-field-line coordinates (psi,theta,phi), gauge xi^phi=0
# (the energy without the gamma term does not depend on the part of xi along B), Fourier in theta, X piecewise linear in s=sqrt(psi/psib),
# 4 Gauss points per cell; W is free at every Gauss point and eliminated exactly: a conforming Ritz method, so in exact arithmetic 'unstable' is never an artefact of the elements, and all values are UPPER bounds.
# 2dW = int J { g_ij Q^i Q^j + F' A.Q + P R^2 grad phi.(xi x Q) - P X div xi }, A=(W,-qX,X), JQ=curl A. The gamma term (>=0) is dropped: a stronger test.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, resource, sys
from scipy.linalg import cholesky_banded, cho_solve_banded, LinAlgError
from equilibrium import Eq
def theta_map(e,sr,Nt=256):
    t=2*np.pi*np.arange(Nt)/Nt; R,Z,Rs,Rt,Zs,Zt=e.surf(sr,t); Js=R*(Rt*Zs-Rs*Zt); sg=np.sign(Js.mean()); F=e.F(e.pb*sr*sr)
    f=F*sg*Js/(2*e.pb*sr)/R**2; q=f.mean(); c=np.fft.fft(f/q)/Nt; k=np.fft.fftfreq(Nt,1/Nt); ck=np.where(k==0,0,c/np.where(k==0,1,1j*k)); per=np.fft.ifft(ck*Nt).real; per0=per[0]
    return t,q,t+per-per0,f/q,ck,k,per0,sg
def geom(e,sr,Nth):
    h=1e-4*sr; t,q,th,tht,ck,k,p0,sg=theta_map(e,sr); _,qp,thp,_,ckp,_,p0p,_=theta_map(e,sr+h); _,qm,thm,_,ckm,_,p0m,_=theta_map(e,sr-h)
    x=2*np.pi*np.arange(Nth)/Nth; tt=np.interp(x,np.append(th,th[0]+2*np.pi),np.append(t,2*np.pi))
    ev=lambda c,p0,tt:(tt+(np.exp(1j*np.outer(tt,k))@c).real-p0)
    for _ in range(30): ft=1+(np.exp(1j*np.outer(tt,k))@(1j*k*ck)).real; tt=tt-(ev(ck,p0,tt)-x)/ft
    assert abs(ev(ck,p0,tt)-x).max()<1e-10
    ft=1+(np.exp(1j*np.outer(tt,k))@(1j*k*ck)).real; ths=(ev(ckp,p0p,tt)-ev(ckm,p0m,tt))/(2*h); dp=1/(2*e.pb*sr)
    R,Z,Rs,Rt,Zs,Zt=e.surf(sr,tt); Rth,Zth=Rt/ft,Zt/ft; Rp,Zp=(Rs-Rth*ths)*dp,(Zs-Zth*ths)*dp; qpr=(qp-qm)/(2*h)*dp; psi=e.pb*sr*sr; F=e.F(psi); Fp=-e.A/F
    J=q*R*R/F; Jchk=abs(R*abs(Rth*Zp-Rp*Zth)/J-1).max(); Jp=J*(qpr/q+2*Rp/R-Fp/F)
    return dict(q=q,qp=qpr,F=F,Fp=Fp,J=J,Jp=Jp,R=R,g11=Rp**2+Zp**2,g12=Rp*Rth+Zp*Zth,g22=Rth**2+Zth**2,chk=Jchk,x=x)
def assemble(e,n,Nr,ms,Nth=128,nd=None):
    M=len(ms); m=np.asarray(ms,float); nd=np.linspace(0,1,Nr+1) if nd is None else nd; nb=2*M; Nn=(Nr-1)*M; A=np.zeros((nb,Nn)); B=np.zeros((nb,Nn)); ch=0
    gx,gw=np.polynomial.legendre.leggauss(4)
    for jq in range(4*Nr):
        j=jq//4; ds=nd[j+1]-nd[j]; f2=(1+gx[jq%4])/2; f1=1-f2; sm=nd[j]+f2*ds
        G=geom(e,sm,Nth); ch=max(ch,G['chk']); jac=2*e.pb*sm; dps=jac*ds; q,J=G['q'],G['J']; E=np.exp(1j*np.outer(G['x'],m)); w=2*np.pi/Nth*jac*ds*gw[jq%4]/2
        O=np.zeros_like(E); X=np.hstack([E,O,O]); Xp=np.hstack([O,E,O]); W=np.hstack([O,O,1j*E]); dth=lambda f:f*np.tile(1j*m,3)      # W coefficient taken as i*real: matrices real by up-down symmetry
        a1=dth(X)-1j*n*q*X; a2=-1j*n*W-Xp; a3=-G['qp']*X-q*Xp-dth(W); c=lambda v:v[:,None]
        ip=lambda f,g,wt:(f.conj()*c(wt*w)).T@g
        S=ip(a1,a1,G['g11']/J)+ip(a2,a2,G['g22']/J)+ip(a3,a3,G['R']**2/J)+2*ip(a1,a2,G['g12']/J)
        # current and pressure terms after exact integration by parts (the total psi-derivative -P d_psi(J X^2) and the qXX' terms cancel):
        #   F' (2 W (d_theta+q d_phi) X - q' X^2) + 2 P J X d_phi W
        S=S+G['Fp']*(2*ip(W,a1,1+0*J)-G['qp']*ip(X,X,1+0*J))+2*e.P*ip(X,-1j*n*W,J)
        S=(S+S.conj().T)/2; im=abs(S.imag).max()/abs(S.real).max(); assert im<1e-8,im; S=S.real
        S=S[:2*M,:2*M]-S[:2*M,2*M:]@np.linalg.solve(S[2*M:,2*M:],S[2*M:,:2*M])      # minimise over W
        I=np.eye(M); d=1/dps; T=np.block([[f1*I,f2*I],[-I*d,I*d]]); K=T.T@S@T; Mx=ip(E,E,J).real; T2=np.hstack([f1*I,f2*I]); MM=T2.T@Mx@T2
        for a in range(2):
            for b in range(2):
                ia,ib=j-1+a,j-1+b
                if 0<=ia<Nr-1 and 0<=ib<Nr-1:
                    for (Mat,out) in((K,A),(MM,B)):
                        blk=Mat[a*M:(a+1)*M,b*M:(b+1)*M]
                        r,cc=np.indices((M,M)); gi,gj=ia*M+r,ib*M+cc; up=gi<=gj; out[nb-1+(gi-gj)[up],gj[up]]+=blk[up]
    return A,B,ch
def pd(A):
    try: return cholesky_banded(A,check_finite=False)
    except LinAlgError: return None
def bmul(B,v):
    nb=B.shape[0]; y=B[-1]*v
    for k in range(1,nb): y[:-k]+=B[nb-1-k,k:]*v[k:]; y[k:]+=B[nb-1-k,k:]*v[:-k]
    return y
def lowest(A,B,it=400):
    c=pd(A)
    if c is None: return None
    v=np.random.default_rng(1).normal(size=A.shape[1]); mu=0; V=[]
    from scipy.sparse.linalg import eigsh,LinearOperator
    N=A.shape[1]; op=LinearOperator((N,N),matvec=lambda x:bmul(B,x)); mi=LinearOperator((N,N),matvec=lambda x:cho_solve_banded((c,False),x)); am=LinearOperator((N,N),matvec=lambda x:bmul(A,x))
    return 1/eigsh(op,k=1,M=am,Minv=mi,which='LA',return_eigenvectors=False,tol=1e-7)[0]
def modes(n,q0,qe,extra): return list(range(int(np.floor(n*q0))-extra,int(np.ceil(n*qe))+extra+1))
if __name__=="__main__":
    sel=sys.argv[1]; ns=[int(v) for v in sys.argv[2].split(',')]
    e=Eq(sel); qe=theta_map(e,1.0)[1]; print(sel,'F0^2',e.F2,'q0 %.4f (formula %.4f), q edge %.4f'%(theta_map(e,1e-3)[1],e.q0,qe))
    for n in ns:
        out=[]
        for Nr,ex in ((16,6),(32,8),(64,10)):
            A,B,ch=assemble(e,n,Nr,modes(n,e.q0,qe,ex)); lm=lowest(A,B); C=A-0.05*B; out.append('%s (N=%d, dW-0.05 X^2 positive %s)'%('unstable' if lm is None else '%.4f'%lm,A.shape[1],pd(C) is not None))
        print('  n=%d  min 2dW/int X^2:'%n,'; '.join(out),' Jacobian check %.0e'%ch); sys.stdout.flush()
    for n in ns[:3]:   # marginal F0: where the discrete energy loses positivity
        lo,hi=0.1*e.F2min,e.F2min
        for _ in range(8):
            mid=(lo+hi)/2; ee=Eq(sel,F2=mid)
            if mid<=2*ee.A*ee.pb*1.02: lo=mid; continue
            A,B,_=assemble(ee,n,32,modes(n,ee.q0,theta_map(ee,1.0)[1],8)); lo,hi=(lo,mid) if pd(A) is not None else (mid,hi)
        print('  n=%d unstable below F0^2=%.2f, q0=%.3f, q edge %.3f'%(n,hi,Eq(sel,F2=hi).q0,theta_map(Eq(sel,F2=hi),1.0)[1])); sys.stdout.flush()
    print('RESULT modes_test',sel,'done, rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
