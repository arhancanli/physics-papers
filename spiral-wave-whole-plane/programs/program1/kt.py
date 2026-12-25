# kill tests 2 and 3 (floating point): tail constant and norm of the bordered inverse in weighted spaces
import numpy as np, sys, os, resource
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from train import *; from spiral import Disk, disp
from scipy.linalg import lapack
def series2(Q,om,k,p,J):
    """U=sum Q_j r^-j, phi'=a=sum a_j r^-j, Q_j orthogonal to Q' (j>=1)"""
    N=len(Q); m,D,D2=ops(N); K=Kop(N,om); V=K@Q; a_,b_,e_=p
    B0=k*k*D2+om*D+np.diag(fu(Q,V,p))+fv(Q,V,p)[:,None]*K; Qp=D@Q; ad=np.linalg.svd(B0)[0][:,-1]
    q=[Q]; a=[k]
    def resid(q,a,j):
        q=q+[np.zeros(N)]*(j+1-len(q)); a=a+[0.]*(j+1-len(a)); v=[K@x for x in q]
        w=[-(v[i]+(b_ if i==0 else 0))/a_+q[i] for i in range(j+1)]; o=[(1. if i==0 else 0.)-q[i] for i in range(j+1)]
        g=[sum(q[i]*o[l-i] for i in range(l+1)) for l in range(j+1)]; R=sum(g[i]*w[j-i] for i in range(j+1))/e_+om*D@q[j]
        aa=[sum(a[i]*a[l-i] for i in range(l+1)) for l in range(j+1)]
        R=R+sum(aa[i]*(D2@q[j-i]) for i in range(j+1))
        for i in range(j): R=R+(2*a[i]*(-(j-1-i))-i*a[i]+a[i])*(D@q[j-1-i])     # 2a d_r d_psi, a' d_psi, a/r d_psi
        if j>=2: R=R+D2@q[j-2]+((j-2)*(j-1)-(j-2))*q[j-2]
        return R
    M=np.block([[B0,ad[:,None]],[Qp[None,:],np.zeros((1,1))]])
    for j in range(1,J+1):
        R=resid(q,a,j); aj=-(ad@R)/(2*k*(ad@(D2@Q))); a=a+[aj]; R=resid(q,a,j); q=q+[np.linalg.solve(M,np.append(-R,0))[:N]]
    return q,a,ad,B0,K
def tail(Q,om,k,p,cg):
    N=len(Q); m,D,D2=ops(N); q,a,ad,B0,K=series2(Q,om,k,p,8); I=np.eye(N); Qp=D@Q
    print('a_j',['%.4g'%x for x in a],'\n sup|Q_j|',['%.3g'%np.abs(x).max() for x in q]); e=ad/(ad@Qp)
    S1=np.outer(D@q[1],e)
    N0=np.diag(fu(Q,K@Q,p))+fv(Q,K@Q,p)[:,None]*K
    for pw in(2.,4.,6.):
        for r in(25.,50.,100.,200.):
            U=sum(q[j]*r**-j for j in range(6)); V=K@U; NU=np.diag(fu(U,V,p))+fv(U,V,p)[:,None]*K
            ar=sum(a[j]*r**-j for j in range(6)); adr=-sum(j*a[j]*r**(-j-1) for j in range(6)); best=[0,0,0]
            for x in np.concatenate([np.linspace(0,1,21),np.linspace(1.3,12,24)]):
              for sg in(1,-1):
                mu=1j*x*sg-pw/r; B=k*k*D2+2*mu*k*D+mu*mu*I+om*D+N0; Bi=np.linalg.inv(B)
                Lr=ar*ar*D2+2*mu*ar*D+mu*mu*I+adr*D+(mu*I+ar*D)/r+D2/r/r+om*D+NU
                LS=Lr@(I+S1/r)-2/r/r*(mu*I+ar*D)@S1-(1/r/r)*S1+2/r**3*S1
                best=[max(best[0],np.linalg.norm((LS-B)@Bi,2)),max(best[1],np.linalg.norm((Lr-B)@Bi,2)),max(best[2],np.linalg.norm(Bi,2))]
            print('  p %g r %g: |(L S-B)B^-1| %.3f  without S %.3f  |B^-1| %.2f'%(pw,r,*best))
    return q,a,ad
def core(f,R,pw,r1):
    z=np.load(f); U=z['U'];om=float(z['om']);h=float(z['h']);N=int(z['N']);p=tuple(z['p']);k=float(z['k']);be=float(z['be'])
    nr=int(R/h); U=U[:nr]; d=Disk(p,h,nr,N,k,be); ab,kl,_=d.lin(U,om); n=nr*N
    # Dirichlet instead of the even reflection: remove reflected contributions by a penalty on the last 3 rows (Z=0 there)
    r=d.r; w=np.where(r<r1,1.,(r/r1)**pw); wy=w*np.maximum(1,r/r1); mea=np.sqrt(r*h*2*np.pi/N)
    sx=np.repeat(w*mea,N); sy=np.repeat(wy*mea,N)   # A = sx L^-1 sy^-1
    # Matrix of sy L sx^-1 in band form
    for t in range(ab.shape[0]):
        off=t-kl; rows=np.arange(n)+off; ok=(rows>=0)&(rows<n); ab[t,ok]*=sy[rows[ok]]/sx[ok]
    last=(nr-3)*N
    for t in range(ab.shape[0]):
        off=t-kl; rows=np.arange(n)+off; ok=(rows>=last)&(rows<n); ab[t,ok]=0; 
        if off==0: ab[t,last:]=1.0*sy[last:]/sx[last:]*50
    V=U@Kop(N,om).T; g0=np.zeros((nr,N)); m,D,D2=ops(N); g0[:,:]=np.exp(-((r-1.0)/.8)**2)[:,None]*(U@D.T); g0=g0.ravel()*sy; g0/=np.linalg.norm(g0)
    Q,kk,cg=disp(p,om,N=N); B0=kk*kk*D2+om*D+np.diag(fu(Q,Kop(N,om)@Q,p))+fv(Q,Kop(N,om)@Q,p)[:,None]*Kop(N,om); ad=np.linalg.svd(B0)[0][:,-1]
    ir=nr-int(4/h); prof=U[ir]; sh=np.argmax([Q@np.roll(prof,-j) for j in range(N)]); row=np.zeros((nr,N)); row[ir]=np.roll(ad,sh); row=row.ravel()/sx; row/=np.linalg.norm(row)
    AB=np.zeros((3*kl+1,n)); AB[kl:]=ab; del ab; lu,ip,info=lapack.dgbtrf(AB,kl,kl,overwrite_ab=1); del AB
    sol=lambda b,t: lapack.dgbtrs(lu,kl,kl,b,ip,trans=t)[0]
    c=sol(-g0,0); rc=row@c; ct=sol(row,1); 
    def app(g): x=sol(g,0); s=-(row@x)/rc; return x+s*c,s
    def appT(y,s=0.):  # transpose of g->(x,s)
        t=-(c@y+s)/rc; return sol(y+t*row,1)
    rng=np.random.default_rng(1); g=rng.standard_normal(n); g/=np.linalg.norm(g); ol=0
    for i in range(300):
        x,s=app(g); y=appT(x,s); lam=np.linalg.norm(y); g=y/lam
        if abs(lam-ol)<1e-5*lam: break
        ol=lam
    x,s=app(g); X=(x.reshape(nr,N)**2).sum(1); print('core R %g p %g r1 %g: norm of the bordered inverse %.2f (it %d), s part %.3f, mass centre r=%.1f, source centre r=%.1f'%(R,pw,r1,np.sqrt(lam),i,abs(s),(X*r).sum()/X.sum(),((g.reshape(nr,N)**2).sum(1)*r).sum()),'rss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True)
if __name__=="__main__":
    f=sys.argv[1]; z=np.load(f); om=float(z['om']); p=tuple(z['p']); Q,k,cg=disp(p,om,N=128); q,a,ad=tail(Q,om,k,p,cg)
    U=z['U']; h=float(z['h']); N=int(z['N']); r=(np.arange(len(U))+.5)*h
    for R in(8,12,16,20):
        i=int(R/h); J=[np.real(np.fft.ifft(np.fft.fft(sum(q[j]*r[i]**-j for j in range(J+1)))[np.r_[0:N//2,128-N//2:128]]*N/128)) for J in(0,1,2,3,5,7)]
        out=[]
        for prof in J:
            Fh=np.fft.fft(prof); m=np.fft.fftfreq(N,1/N); G=np.fft.fft(U[i]); s=np.linspace(0,2*np.pi,4001); 
            dist=lambda t: np.linalg.norm(Fh*np.exp(1j*m*t)-G)/N
            t=min(s,key=dist)
            for w in(1e-3,1e-5,1e-7): t=min(t+np.linspace(-2*w,2*w,81),key=dist)
            out.append(dist(t))
        print('r %.2f rms distance spiral - series of order 0,1,2,3,5,7:'%r[i],' '.join('%.1e'%x for x in out))
    for R,pw,r1 in((16,4.,8.),(24,4.,8.),(24,2.,8.),(24,0.,8.),(24,4.,12.)): core(f,R,pw,r1)
