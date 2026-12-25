# Newton for the rigidly rotating spiral in sheared polar coordinates psi=theta+phi(r) (floating point). 6th order differences in r, Fourier in psi
import numpy as np, sys, os, resource
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from train import *
from scipy.linalg import solve_banded, lu_factor
c1=np.array([-1,9,-45,0,45,-9,1])/60.; c2=np.array([2,-27,270,-490,270,-27,2])/180.
class Disk:
    def __init__(s,p,h,nr,N,k,be,r0=1.5):
        s.p=p;s.h=h;s.nr=nr;s.N=N;s.k=k;s.be=be; s.r=(np.arange(nr)+.5)*h; r=s.r; q=np.sqrt(r*r+r0*r0)
        s.a=k*r/q+be*r/(r*r+r0*r0); s.ap=k*r0*r0/q**3+be*(r0*r0-r*r)/(r*r+r0*r0)**2; s.phi=k*(q-r0)+be*.5*np.log(1+r*r/r0/r0)
        s.m,s.D,s.D2=ops(N)
    def nb(s,i,j):  # neighbour index and shift flag
        l=i+j
        if l<0: return -1-l,True
        if l>=s.nr: return 2*s.nr-1-l,False   # even reflection: d_r|_psi U=0 at R=nr*h
        return l,False
    def lin(s,U,om):  # list of (i,l,block) for the linear operator; also residual
        N=s.N; K=Kop(N,om); P=np.roll(np.eye(N),N//2,axis=1); V=U@K.T
        kl=3*N+N-1; ab=np.zeros((2*kl+1,s.nr*N)); I=np.eye(N)
        def add(i,l,Bk):
            ri=np.arange(N)[:,None]+i*N; cj=np.arange(N)[None,:]+l*N; ri,cj=np.broadcast_arrays(ri,cj); ab[(kl+ri-cj).ravel(),cj.ravel()]+=Bk.ravel()
        res=np.zeros_like(U)
        for i in range(s.nr):
            r=s.r[i];a=s.a[i]; loc=(a*a+1/r/r)*s.D2+(s.ap[i]+a/r+om)*s.D
            res[i]+=loc@U[i]+F(U[i],V[i],s.p)
            add(i,i,loc+np.diag(fu(U[i],V[i],s.p))+fv(U[i],V[i],s.p)[:,None]*K)
            for t in range(7):
                j=t-3; l,sh=s.nb(i,j); X=(c2[t]/s.h**2+c1[t]/s.h/r)*I+2*a*c1[t]/s.h*s.D
                if sh: X=X@P
                add(i,l,X); res[i]+=X@U[l]
        return ab,kl,res
    def newton(s,U,om,it=12,tol=1e-9,verbose=True):
        N=s.N
        for n in range(it):
            ab,kl,res=s.lin(U,om); V=U@Kop(N,om).T
            col=U@s.D.T+fv(U,V,s.p)*(U@dKop(N,om).T)      # d/d omega
            iref=int(min(6.0,s.r[-1]*.6)/s.h); ref=np.zeros_like(U); ref[iref]=s.D@U[iref]
            sol=solve_banded((kl,kl),ab,np.stack([-res.ravel(),-col.ravel()],1),overwrite_ab=True,overwrite_b=True); del ab
            do=-(ref.ravel()@sol[:,0])/(ref.ravel()@sol[:,1]); d=sol[:,0]+do*sol[:,1]; mx=np.abs(d).max(); t=min(1,.4/mx)
            U=U+t*d.reshape(U.shape); om+=t*do
            if verbose: print('   it',n,'res %.2e'%np.abs(res).max(),'step %.2e'%mx,'om %.8f'%om,flush=True)
            if mx<tol: return U,om,True
        return U,om,False
def init(simfile,s,rmax):
    z=np.load(simfile); u=z['u'];x=z['x'];tips=z['tips']; T=tips[-1,0]; q=tips[tips[:,0]>T-12]
    cx=(q[:,1].min()+q[:,1].max())/2; cy=(q[:,2].min()+q[:,2].max())/2; ang=np.unwrap(np.arctan2(q[:,2]-cy,q[:,1]-cx)); sg=np.sign(np.polyfit(q[:,0],ang,1)[0])
    from scipy.ndimage import map_coordinates
    U=np.zeros((s.nr,s.N)); psi=2*np.pi*np.arange(s.N)/s.N; h=x[1]-x[0]
    for i in range(s.nr):
        r=min(s.r[i],rmax); j=min(i,np.searchsorted(s.r,rmax)-1); th=psi-s.phi[j]; X=cx+s.r[j]*np.cos(th); Y=cy+sg*s.r[j]*np.sin(th)
        U[i]=map_coordinates(u,[(X-x[0])/h,(Y-x[0])/h],order=1,mode='nearest')
    return U
def disp(p,om,L=13.5,N=128):
    u,w=ring(14.0,p,N); Q=u if w<0 else u[::-1]; Q,o,ok=newton(Q.copy(),abs(w),2*np.pi/14,p); k=2*np.pi/14
    for i in range(20):
        e=1e-4; Q1,o1,_=newton(Q,o,k+e,p); cg=(o1-o)/e; k+=max(-.03,min(.03,(om-o)/cg)); Q,o,ok=newton(Q,o,k,p)
        if abs(o-om)<1e-11: break
    return Q,k,cg
def series(Q,om,k,p,J):   # far field U=sum Q_j r^-j, a=k+be/r ; returns list Q_j, beta
    N=len(Q); m,D,D2=ops(N); K=Kop(N,om); V=K@Q; a_,b_,e_=p
    B0=k*k*D2+om*D+np.diag(fu(Q,V,p))+fv(Q,V,p)[:,None]*K; Qp=D@Q
    U_,S_,Vt=np.linalg.svd(B0); ad=U_[:,-1]
    def resid(q,be,J):  # coefficients of the residual up to order J
        n=J+1; q=q+[np.zeros(N)]*(n-len(q)); R=[np.zeros(N) for _ in range(n)]
        v=[K@x for x in q]
        def mul(x,y): return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(n)]
        one=[np.ones(N)]+[np.zeros(N)]*(n-1); w=[-(v[j]+(b_ if j==0 else 0))/a_+q[j] for j in range(n)]
        f=mul(mul(q,[one[j]-q[j] for j in range(n)]),w)
        for j in range(n):
            R[j]=f[j]/e_+om*D@q[j]+k*k*D2@q[j]
            if j>=1: R[j]=R[j]+2*k*be*D2@q[j-1]+k*D@q[j-1]-2*k*(j-1)*D@q[j-1]
            if j>=2: R[j]=R[j]+(be*be+1)*D2@q[j-2]+(j-2)*(j-1)*q[j-2]-(j-2)*q[j-2]-2*be*(j-2)*D@q[j-2]+(-be+be)*D@q[j-2]
        return R
    r0=resid([Q],0.0,1)[1]; g=2*k*D2@Q; be=-(ad@r0)/(ad@g); q=[Q]
    for j in range(1,J+1):
        # unknown q_j (mod Qp, normalised) and alpha (Qp part of q_{j-1}) for j>=2
        R=resid(q,be,j)[j]
        if j>=2:
            R2=resid(q[:-1]+[q[-1]+Qp],be,j)[j] if j>2 else resid([q[0],q[1]+Qp],be,j)[j]
            if j==2:  # quadratic in alpha: Newton
                al=0.
                for _ in range(30):
                    f0=ad@resid([q[0],q[1]+al*Qp],be,j)[j]; f1=ad@resid([q[0],q[1]+(al+1e-5)*Qp],be,j)[j]; st=-f0/((f1-f0)/1e-5); al+=st
                    # solvability needs order-1 equation still true (Qp in the kernel)
                    if abs(st)<1e-9: break
            else: al=-(ad@R)/(ad@(R2-R))
            q[-1]=q[-1]+al*Qp; R=resid(q,be,j)[j]
        M=np.block([[B0,ad[:,None]],[Qp[None,:],np.zeros((1,1))]]); q.append(np.linalg.solve(M,np.append(-R,0))[:N])
    return q,be,ad
if __name__=="__main__":
    p=tuple(float(x) for x in sys.argv[1:4]); simf=sys.argv[4]; out=sys.argv[5]; h=float(sys.argv[6]); N=int(sys.argv[7]); Rs=[float(x) for x in sys.argv[8].split(',')]
    om=float(sys.argv[9]); Q,k,cg=disp(p,om); q,be,ad=series(Q,om,k,p,3); print('start k %.5f L %.3f cg %.3f beta %.4f'%(k,2*np.pi/k,cg,be),'|Q_j|',[float('%.3g'%np.abs(x).max()) for x in q])
    d=Disk(p,h,int(Rs[0]/h),N,k,be); U=init(simf,d,Rs[0]-1); 
    for R in Rs:
        nr=int(round(R/h))
        if nr>d.nr:
            k2=k; e=Disk(p,h,nr,N,k,be); U=np.vstack([U]+[U[-1:]]*(nr-d.nr)); d=e
        U,om,ok=d.newton(U,om,it=25); print('R',R,'omega %.9f'%om,ok,'rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,flush=True)
        if not ok: break
    Q,k,cg=disp(p,om); q,be,ad=series(Q,om,k,p,8); print('final k %.8f L %.4f cg %.4f beta %.5f'%(k,2*np.pi/k,cg,be),'|Q_j|',[float('%.3g'%np.abs(x).max()) for x in q])
    np.savez(out,U=U,om=om,h=h,N=N,k=d.k,be=d.be,kt=k,bet=be,q=np.array(q),p=p,ad=ad,cg=cg)
