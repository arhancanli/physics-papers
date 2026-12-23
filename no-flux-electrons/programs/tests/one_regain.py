# (1) algebra of the feedback K = U^{-1}Q/2 for Hermitian Q that is not positive; (2) bound of the low-mode price; d = 3, L = 4 torus, random gauge field.
import numpy as np, itertools, resource
rng=np.random.default_rng(2); L=4; pts=list(itertools.product(range(L),repeat=3)); ix={p:i for i,p in enumerate(pts)}; V=len(pts); h=np.zeros((V,V),complex)
for p in pts:
    for m in range(3):
        q=list(p); q[m]=(q[m]+1)%L; a=np.exp(1j*rng.normal()*.8); h[ix[p],ix[tuple(q)]]+=a; h[ix[tuple(q)],ix[p]]+=np.conj(a)
D=6*np.eye(V)-h; eps=np.diag([(-1.)**sum(p) for p in pts]); lam,Uu=np.linalg.eigh(h); f=lambda F:(Uu*F(lam))@Uu.conj().T
W=rng.uniform(.5,1,V); W*=.97/np.linalg.eigvalsh(np.diag(W**.5)@np.linalg.inv(D)@np.diag(W**.5))[-1]; w=np.diag(W**.5); wi=np.diag(W**-.5)
gam=.02; Vm=np.diag(rng.uniform(0,.05,V)); P=D+Vm+gam*np.eye(V); m=2.; bp=.11
chi=lambda t:np.clip((np.abs(t)-(6-2*m))/m,0,1)**2*(3-2*np.clip((np.abs(t)-(6-2*m))/m,0,1)); ct=lambda t:np.sqrt(np.maximum(0,1-chi(t)**2))
Q1=f(chi)@np.diag(W)@f(chi); Q2=f(ct)@w@f(lambda t:1-bp*(6-t))@w@f(ct); Q=Q1+Q2; top=np.linalg.eigvalsh(wi@Q@wi); s=.6
Vh=np.eye(V,dtype=complex); n=400; ds=s/n; K=lambda sg:np.linalg.solve(P-sg*Q,Q/2)
for i in range(n):   # Runge-Kutta for Vh' = -Vh K
    sg=i*ds; k1=-Vh@K(sg); k2=-(Vh+ds/2*k1)@K(sg+ds/2); k3=-(Vh+ds/2*k2)@K(sg+ds/2); k4=-(Vh+ds*k3)@K(sg+ds); Vh=Vh+ds/6*(k1+2*k2+2*k3+k4)
T=Vh@K(s); U=P-s*Q; print("w^-1 Q w^-1 spectrum in",np.round(top[[0,-1]],3)); print("|Vh*P Vh - U| =",np.linalg.norm(Vh.conj().T@P@Vh-U,2),"; |T*P Vh - Q/2| =",np.linalg.norm(T.conj().T@P@Vh-Q/2,2))
r=np.linalg.eigvalsh(np.linalg.inv(w@np.linalg.inv(P)@w)-s*(wi@Q@wi))[0]; c0=np.abs(top).max()
print("norm of w^-1 T*P w^-1 =",np.linalg.norm(wi@T.conj().T@P@wi,2)," bound (c0/2) exp(s c0/(2r)) =",c0/2*np.exp(s*c0/(2*r)))
phi=f(lambda t:np.sqrt((6+gam)/((6+gam)**2-t**2))); tn=np.linalg.svd(phi@Q1,compute_uv=False).sum(); cl=(phi@f(chi)); bd=sum(W[x]*np.linalg.norm(cl[:,x])*np.linalg.norm(f(chi)[:,x]) for x in range(V))
print("trace norm of phi Q_1 =",tn,"<= bound",bd); E=Q1@np.linalg.inv(D+gam*np.eye(V))@Q1; print("even part of Q1(D+g)^-1Q1 = Q1 phi^2 Q1:",np.linalg.norm((E+eps@E@eps)/2-Q1@phi@phi@Q1))
# (3) rotation inequality: XXZ ground state, open box inside: ring of 10, Dl<1: <S1S1> >= -<S3S3>
def ring(n,Dl):
    H=np.zeros((2**n,2**n))
    for b in range(2**n):
        for x in range(n):
            y=(x+1)%n; sx,sy=(b>>x&1)-.5,(b>>y&1)-.5; H[b,b]+=2*Dl*sx*sy
            if sx*sy<0: H[b^(1<<x)^(1<<y),b]-=1
    e,v=np.linalg.eigh(H); v=v[:,0]; B=-sum(v[b]*v[b^(1<<x)^(1<<(x+1)%n)]*(-1) for b in range(2**n) for x in range(n) if (b>>x&1)!=(b>>(x+1)%n&1))/n; z=sum(v[b]**2*((b>>x&1)-.5)*((b>>(x+1)%n&1)-.5) for b in range(2**n) for x in range(n))/n
    return B/4,-z,-e[0]/n
for Dl in (.3,.977,.999): p,r_,e=ring(8,Dl); print(f"ring 8, Dl={Dl}: <S1S1>={p:.5f} >= -<S3S3>={r_:.5f}; energy per site {e:.4f} >= 0.5; check {4*p+2*Dl*r_:.4f}")
print("RESULT done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
