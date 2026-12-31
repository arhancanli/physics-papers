# The scalar non-local form of the eigenvalue problem (gates eliminated). Weight exp(az), a=K/2: v=exp(-az)u solves
# -v''/K+(K/4+lam+c)v + (g-c)v + sum_i G_i T_i v = 0,  T_i v(z)=int_{-inf}^z exp(-(lam+a)(z-t)-int_t^z gam_i) F_i(t) v(t) dt.
# 1+A(lam), A = E*[(g-c)+sum G_i T_i], E(x)=q exp(-kap|x|), kap^2=K(K/4+lam+c), q=K/(2 kap).  M(lam)=(A~ hat_j)(x_i), coefficients piecewise linear.
import numpy as np
class BS:
    def __init__(s,x,co,rest,K,nq=14):  # co=(g,G(3),gam(3),F(3)) at nodes x; rest = values outside
        s.x=x; s.h=np.diff(x); s.n=len(x); s.K=K; s.a=K/2; s.g,s.G,s.ga,s.F=co; s.r=rest; s.c=rest[0]
        t,w=np.polynomial.legendre.leggauss(nq); s.xi=(t+1)/2; s.wt=w/2
    def kap(s,lam): k=np.sqrt(complex(s.K*(s.K/4+lam+s.c))); return k,s.K/(2*k)
    def local(s,lam):
        h=s.h[:,None]; y=h*s.xi; k,q=s.kap(lam); lin=lambda f,Y:f[:-1].reshape((-1,)+(1,)*(Y.ndim-1))+np.diff(f).reshape((-1,)+(1,)*(Y.ndim-1))*(Y/h.reshape((-1,)+(1,)*(Y.ndim-1)))
        eR=np.exp(-k*(h-y))*s.wt*h; eL=np.exp(-k*y)*s.wt*h; g=lin(s.g,y)-s.c; ph=y/h
        R=[(eR*g*(1-ph)).sum(1),(eR*g*ph).sum(1)]; L=[(eL*g*(1-ph)).sum(1),(eL*g*ph).sum(1)]; Rw=[];Lw=[];d=[];p=[];r=[]
        yy=np.concatenate([y,h],1); t=yy[:,:,None]*s.xi
        for i in range(3):
            s0=np.diff(s.ga[i])[:,None]/h; g0=s.ga[i][:-1,None]
            H=np.exp(-(lam+s.a+g0)*yy-s0*yy**2/2)
            J=np.exp(-(lam+s.a+g0[:,:,None])*(yy[:,:,None]-t)-s0[:,:,None]*(yy[:,:,None]**2-t**2)/2)*lin(s.F[i],t)*s.wt*yy[:,:,None]
            f=t/h[:,:,None]; I0=(J*(1-f)).sum(2); I1=(J*f).sum(2); Gi=lin(s.G[i],y)
            for Q,Qw,e in ((R,Rw,eR),(L,Lw,eL)): Q[0]=Q[0]+(e*Gi*I0[:,:-1]).sum(1); Q[1]=Q[1]+(e*Gi*I1[:,:-1]).sum(1); Qw.append((e*Gi*H[:,:-1]).sum(1))
            d.append(H[:,-1]);p.append(I0[:,-1]);r.append(I1[:,-1])
        return k,q,R,L,np.array(Rw),np.array(Lw),np.array(d),np.array(p),np.array(r)
    def M(s,lam):
        n=s.n; k,q,R,L,Rw,Lw,d,p,r=s.local(lam); om=np.zeros((3,n),complex); LL=np.zeros((n,n),complex); f=np.zeros((n,n),complex); ek=np.exp(-k*s.h); fr=np.zeros(n,complex)
        for j in range(n-1):
            LL[j]=Lw[:,j]@om; LL[j,j]+=L[0][j]; LL[j,j+1]+=L[1][j]
            fr=ek[j]*fr+Rw[:,j]@om; fr[j]+=R[0][j]; fr[j+1]+=R[1][j]; f[j+1]=fr
            om*=d[:,j,None]; om[:,j]+=p[:,j]; om[:,j+1]+=r[:,j]
        fl=sum(s.r[1][i]/(k+lam+s.a+s.r[2][i])*om[i] for i in range(3)); f[n-1]+=fl
        for j in range(n-2,-1,-1): fl=ek[j]*fl+LL[j]; f[j]+=fl
        return q*f
