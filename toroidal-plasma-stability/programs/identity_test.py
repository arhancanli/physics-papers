# Floating point test of the algebra of Theorem 1 and Theorem 2 in CARTESIAN coordinates, for random displacement fields xi (no boundary condition is needed pointwise).
# Checked at random points of each plasma: (a) J=curl B, J x B=grad p; (b) J=mu B+grad psi x V, V.B=P, curl V x B=lam grad psi with the explicit formula for lam;
# (c) |Q|^2-xi.(J x Q)+(xi.grad p)div xi = |Q|^2-mu A.Q+2X V.Q+lam X^2-div(X (V.xi) B) with Q=curl(xi x B), A=xi x B, X=xi.grad psi.
# All derivatives by complex steps (exact up to rounding), so no formula of the paper is used for them.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from equilibrium import Eq
H=1e-30; rng=np.random.default_rng(20261224)
cross=lambda a,b:np.array([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]); dot=lambda a,b:sum(p*q for p,q in zip(a,b))
def jac(f,x):  # D[i][...]=d f/d x_i
    out=[]
    for i in range(3):
        y=x.astype(complex); y[i]=y[i]+1j*H; out.append(np.imag(f(y))/H)
    return out
def curl(f,x): D=jac(f,x); return np.array([D[1][2]-D[2][1],D[2][0]-D[0][2],D[0][1]-D[1][0]])
def div(f,x): D=jac(f,x); return D[0][0]+D[1][1]+D[2][2]
def cart(x,vR,vf,vZ): R=np.sqrt(x[0]**2+x[1]**2); return np.array([(vR*x[0]-vf*x[1])/R,(vR*x[1]+vf*x[0])/R,vZ+0*R])
def base(e,x):
    r=x[0]**2+x[1]**2; R=np.sqrt(r); s=r-1; L=np.log(r)/s; w=e.al*r+1-e.al; U=s*(e.k2/4*s+e.d*(r*L-1)); psi=w*x[2]**2+U
    return r,R,s,L,w,U,psi,2*R*(e.al*x[2]**2+s*(e.k2/2+e.d*L)),2*w*x[2]
def B(e,x): r,R,s,L,w,U,psi,pR,pZ=base(e,x); return cart(x,pZ/R,np.sqrt(e.F2-2*e.A*psi)/R,-pR/R)
def gpsi(e,x): b=base(e,x); return cart(x,b[7],0*b[7],b[8])
def bm(e,r,Z):
    z=Z*Z; s=r-1; L=np.log(r)/s; w=e.al*r+1-e.al; Ux=e.k2/4*s+e.d*(r*L-1); U=s*Ux; psi=w*z+U; u=1/e.F2; M=e.A+e.P; Y=e.k2/2+e.d*L
    f=np.sqrt(1-2*e.A*u*psi); fU=np.sqrt(1-2*e.A*u*U); m0=(e.P+2*e.A*M*u*Ux/(1+fU))/(2*r*Y); m1=sum(c*s**i*z**k for i,k,c in e.mono)
    return M*e.A*u/(fU+f)-(r/w)*(e.al*m0+(e.al*z+s*Y)*m1),m0+z*m1,f
def V(e,x): r=x[0]**2+x[1]**2; R=np.sqrt(r); b,m,f=bm(e,r,x[2]); return cart(x,x[2]*b/R,((e.A+e.P)/e.F0-e.A/(e.F0*f))/R,-m)
ok=True
for n in 'ABC':
    for fac in (1,1.7,25):
        e=Eq(n); e=Eq(n,F2=fac*e.F2min)
        N=4000; r=rng.uniform(e.rl,e.rh,N); Z=rng.uniform(-e.ZB,e.ZB,N); t=rng.uniform(0,2*np.pi,N); R=np.sqrt(r); k=e.psi(R,Z)<=e.pb; x=np.array([R*np.cos(t),R*np.sin(t),Z])[:,k]
        c0,c1,c2,c3=rng.normal(size=3),rng.normal(size=(3,3)),rng.normal(size=(3,3,3)),rng.normal(size=(3,3))
        xi=lambda y:np.array([c0[i]+sum(c1[i,j]*y[j] for j in range(3))+sum(c2[i,j,l]*y[j]*y[l] for j in range(3) for l in range(3))+np.sin(3*dot(c3[i],y)) for i in range(3)])
        b,g,v,h=B(e,x),gpsi(e,x),V(e,x),xi(x); J=curl(lambda y:B(e,y),x); mu=(e.A+e.P)/e.F0; gp=-e.P*g
        rel=lambda a,c:float(np.abs(a-c).max()/max(np.abs(a).max(),np.abs(c).max()))
        rr=x[0]**2+x[1]**2; ds=lambda i,q:np.imag(bm(e,rr+1j*H*(q=='r'),x[2]+1j*H*(q=='z'))[i])/H; bb,mm,f=bm(e,rr,x[2])
        lam=-2*ds(1,'r')-(bb+x[2]*ds(0,'z'))/rr+e.A**2/(e.F2*f*f*rr); cV=curl(lambda y:V(e,y),x)
        er=[rel(cross(J,b),gp),rel(J,mu*b+cross(g,v)),rel(dot(v,b),e.P+0*lam),float(np.abs(cross(cV,b)-lam*g).max()/np.abs(lam*g).max())]
        Q=curl(lambda y:cross(xi(y),B(e,y)),x); X=dot(h,g); A=cross(h,b); dv=div(xi,x)
        flux=lambda y:dot(xi(y),gpsi(e,y))*dot(V(e,y),xi(y))*B(e,y)
        lhs=dot(Q,Q)-dot(h,cross(J,Q))+dot(h,gp)*dv; rhs=dot(Q,Q)-mu*dot(A,Q)+2*X*dot(v,Q)+lam*X*X-div(flux,x); er.append(rel(lhs,rhs))
        ok&=max(er)<1e-10; print(n,'F0^2=%.1f'%e.F2,'points',x.shape[1],'largest relative errors: J x B=grad p %.0e; decomposition %.0e; V.B=P %.0e; curl V x B=lam grad psi %.0e; energy identity %.0e'%tuple(er))
print('RESULT identity_test','OK' if ok else 'FAIL')
