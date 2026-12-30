"""Test of Lemma 3.1 (|<S3S3>|<=<S1S1> for bond-dependent D) and of the uniqueness of the ground state, floating point; control with D>1."""
import numpy as np
rng=np.random.default_rng(7); s1=np.array([[0,.5],[.5,0]]);s2=np.array([[0,-.5],[.5,0]]);s3=np.diag([.5,-.5])   # s2 = real form: S2S2' = -(s2)(s2)'
def at(o,i,n): return np.kron(np.kron(np.eye(2**i),o),np.eye(2**(n-i-1)))
bad=ctl=0; worst=9; gap=9
for k in range(120):
    n=int(rng.integers(4,9)); n=n if k%6==0 else min(n,6); X=[at(s1,i,n) for i in range(n)];Y=[at(s2,i,n) for i in range(n)];Z=[at(s3,i,n) for i in range(n)]
    E={(i,int(rng.integers(0,i))) for i in range(1,n)}|{tuple(sorted(rng.choice(n,2,replace=False).tolist(),reverse=True)) for _ in range(n)}
    c=k%4==3; H=np.zeros((2**n,)*2)
    for q,(i,j) in enumerate(sorted(E)): J=rng.uniform(.2,2);D=rng.uniform(0,.999) if not c else rng.uniform(1.3,2.); H-=J*(X[i]@X[j]-Y[i]@Y[j]-D*Z[i]@Z[j])
    e,v=np.linalg.eigh(H); states=[v[:,:1]@v[:,:1].T]; b=rng.uniform(.3,4); w=np.exp(-b*(e-e[0])); states.append((v*w)@v.T/w.sum())
    if not c: gap=min(gap,e[1]-e[0])
    for r in states:
        for i in range(n):
            for j in range(i):
                t=np.sum(r*(X[i]@X[j]))-abs(np.sum(r*(Z[i]@Z[j])))
                if c: ctl+=t<-1e-9
                else: worst=min(worst,t); bad+=t<-1e-9
assert bad==0 and ctl>0; print('120 random graphs: violations',bad,'smallest difference %.2e'%worst,'; control D>1: violations',ctl)
# uniqueness on tori: Lx x Ly with direction-dependent J, D (odd numbers of sites are always degenerate, so the random graphs above say nothing on this)
for Lx,Ly in ((4,2),(6,1),(8,1),(4,1)):
    n=Lx*Ly; X=[at(s1,i,n) for i in range(n)];Y=[at(s2,i,n) for i in range(n)];Z=[at(s3,i,n) for i in range(n)]; g=9
    for t in range(6):
        Jx,Jy=rng.uniform(.3,3,2); Dx,Dy=rng.uniform(0,.99,2); H=np.zeros((2**n,)*2); ix=lambda x,y:(x%Lx)*Ly+y%Ly
        for x in range(Lx):
            for y in range(Ly):
                for a,b,J,D in ((ix(x,y),ix(x+1,y),Jx,Dx),(ix(x,y),ix(x,y+1),Jy,Dy)):
                    if a!=b: H-=J*(X[a]@X[b]-Y[a]@Y[b]-D*Z[a]@Z[b])
        e,v=np.linalg.eigh(H); M=sum(Z); g=min(g,e[1]-e[0]); assert abs(v[:,0]@(M@M@v[:,0]))<1e-9
    print('torus %dx%d unique, S3=0, smallest gap %.4f'%(Lx,Ly,g))
print('RESULT LEMMA OK')
