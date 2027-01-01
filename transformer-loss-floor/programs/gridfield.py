# Grid optimisation of the dual field (barrier Newton method, floating point). It proves nothing: the proof is ballcheck.py.  Variables as in ballcheck.py.
import numpy as np
C=np.polynomial.chebyshev
def basis(D,u):   # T_i(2u-1) and derivative in u
    U=2*u-1;V=C.chebvander(U,D);W=np.stack([C.chebval(U,C.chebder(np.eye(D+1)[i]))*2 if i else 0*U for i in range(D+1)],1);return V,W
def parts(kind,H,x,y,p1,p2,e):   # A times a positive weight, and its two corner brackets (cylinder); g = lower part of B
    if kind=='ball': d=1-x;return 10-d*(e+4*p1+x*((1-y)*p1**2+y*p2**2))+4*x*((1-y)*p1+y*p2),None,None
    d=1-x;t=1-y;S=e+4*p1+x*p1**2+H*H/4*y*p2**2;b1=8+4*x*p1-d/2*S;b2=8/H**2+4*y*p2-t/2*S;return t*b1+d*b2,b1,b2
def gB(kind,H,x0,x1,y0,y1):       # lower bound of c0+|g0|^2 on a cell (every term is monotone)
    if kind=='ball': return 4/(x1*(1-y0))+2/(1-x0)+4*x0/(1-x0)**2
    return 4/x1+4*x0/(1-x0)**2+8/(H*H*(1-y0))+16*y0/(H*H*(1-y0)**2)
def dE(kind,x,y): return (2*x*(1-y),-2*y*(1-y),2*x*y,2*y*(1-y)) if kind=='ball' else (2*x,0*x,0*x,2*y)
def solve(kind,H,D,n):
    u=np.clip((1-np.cos(np.pi*np.arange(n)/(n-1)))/2,1e-9,1-1e-9);X,Y=[a.ravel() for a in np.meshgrid(u,u,indexing='ij')];e=1-np.r_[1e-9,1e-6,1e-4,1e-3,3e-3,1e-2,3e-2];e=[a.ravel() for a in np.meshgrid(e,e)];X=np.r_[X,e[0]];Y=np.r_[Y,e[1]];Vx,Wx=basis(D,X);Vy,Wy=basis(D,Y)
    idx=[(i,j) for i in range(D+1) for j in range(D+1-i)];I,J=np.array(idx).T;P=Vx[:,I]*Vy[:,J];a,b,c,e=dE(kind,X,Y);Px=Wx[:,I]*Vy[:,J];Py=Vx[:,I]*Wy[:,J]
    E1=a[:,None]*Px+b[:,None]*Py;E2=P+c[:,None]*Px+e[:,None]*Py;del Px,Py;K=len(idx);G=gB(kind,H,X,X,Y,Y)
    if kind=='ball': w0=10+0*X;wE=1-X;l1=-4*(1-X)+4*X*(1-Y);l2=4*X*Y;q1=(1-X)*X*(1-Y);q2=(1-X)*X*Y
    else: d=1-X;t=1-Y;w0=8*t+8/H**2*d;wE=d*t;l1=4*X*t-4*d*t;l2=4*Y*d;q1=d*t*X;q2=d*t*H*H/4*Y
    x=np.zeros(2*K);sg=1/w0;L0=1.;y=G.min()-1;sB=1/G
    ev=lambda x:(lambda p1,p2,e:(p1,p2,(w0-wE*e+l1*p1+l2*p2-q1*p1**2-q2*p2**2)*sg,(G-e)*sB))(P@x[:K],P@x[K:],E1@x[:K]+E2@x[K:])
    def F(x,y,mu):
        _,_,A,B=ev(x);B=B-y*sB;return np.inf if min(A.min(),B.min())<=0 else -y-mu*(np.log(A).sum()+np.log(B).sum())
    mu=1e-2
    while mu>2e-7:
        for _ in range(30):
            p1,p2,A,B=ev(x);B=B-y*sB;h=np.zeros((2*K+1,)*2);g=np.zeros(2*K+1);g[-1]=-1
            for s in range(0,len(X),1200):
                k=slice(s,s+1200);o=sg[k]/A[k];Q=np.c_[P[k]*((l1-2*q1*p1)[k]*o)[:,None]-E1[k]*(wE[k]*o)[:,None],P[k]*((l2-2*q2*p2)[k]*o)[:,None]-E2[k]*(wE[k]*o)[:,None]]
                g[:-1]-=mu*Q.sum(0);h[:-1,:-1]+=mu*Q.T@Q
                for z,q in ((0,q1),(K,q2)): R=P[k]*np.sqrt(2*q[k]*o)[:,None];h[z:z+K,z:z+K]+=mu*R.T@R
                o=sB[k]/B[k];Q=np.c_[-E1[k],-E2[k],-np.ones(len(o))]*o[:,None];g-=mu*Q.sum(0);h+=mu*Q.T@Q
            h[np.diag_indices_from(h)]+=1e-13*np.trace(h)/len(h);dx=-np.linalg.solve(h,g);dec=-g@dx;t=1.;f=F(x,y,mu)
            while t>1e-8 and not F(x+t*dx[:-1],y+t*dx[-1],mu)<=f-.1*t*dec: t/=2
            x=x+t*dx[:-1];y+=t*dx[-1]
            if dec<mu*3 or t<1e-8: break
        mu/=8
    c=np.zeros((2,D+1,D+1));c[0][I,J]=x[:K];c[1][I,J]=x[K:];return c,np.sqrt(y)
