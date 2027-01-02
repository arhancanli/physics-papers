# One unit and one cut bond, written out with explicit electrons: the algebra of Lemma 1; the star of Lemma 5; the upper constant.
from five import *
from scipy.linalg import expm
rng=np.random.default_rng(5)
for even in (False,True):
    v="E" if even else "F"; n,w2,N=unit16(even); n0,_,_=unit16(False)
    A=lambda a,b:n0[a]@n0[b]-n0[b]@n0[a]
    K=expm(np.pi*A(1,4)); I=np.eye(16); th=lambda O:K@O.conj()@K.conj().T
    check(v+": theta fixes all five components and (N_c-N_d)^2",max(abs(th(m)-m).max() for m in n+[np.diag(w2).astype(complex)])<1e-12)
    check(v+": without K the sign of n_5 is wrong",abs(n[4].conj()-n[4]).max()>.1,control=True)
    D=n[3]-1j*n[4]; Ds=D.conj().T; X=lambda m:np.kron(m,I); Y=lambda m:np.kron(I,m)
    check(v+": theta(D) = D* of the mirror unit",abs(th(D)-Ds).max()<1e-12)
    e1=e2=e3=0; c1=9
    for t in range(20):
        e=np.exp(1j*rng.uniform(-np.pi,np.pi)); xi=rng.normal()+1j*rng.normal(); one=np.eye(256)
        d=X(D)-e*Y(D); direct=e*X(Ds)@Y(D)+(e*X(Ds)@Y(D)).conj().T+np.conj(xi)*d+xi*d.conj().T-abs(xi)**2*one
        Q=np.conj(xi)*D+xi*Ds-abs(xi)**2*I; C1,C2=Ds-np.conj(xi)*I,D-xi*I; O1,O2=e*th(Ds),np.conj(e)*th(D)
        e1=max(e1,abs(direct-(X(Q)+X(C1)@Y(O1)+X(C2)@Y(O2))).max())
        plain=X(Ds)@Y(D)+X(D)@Y(Ds)
        e2=max(e2,abs(X(Q)+Y(th(Q))+X(C1)@Y(th(C1))+X(C2)@Y(th(C2))-plain).max())
        e3=max(e3,abs(X(th(O1))@Y(O1)+X(th(O2))@Y(O2)-plain).max())
        c1=min(c1,abs(X(Q)+Y(th(Q))+X(C1)@Y(O1)+X(C2)@Y(O2)-plain).max())
    check(v+": bond with phase and source = Q + C1 O1 + C2 O2",e1<1e-12,"%.1e"%e1)
    check(v+": left half with its mirror image: phase and source are gone",e2<1e-12,"%.1e"%e2)
    check(v+": right half with its mirror image: the same bond",e3<1e-12,"%.1e"%e3)
    check(v+": unreflected right factors do not give it",c1>1e-3,"%.2f"%c1,control=True)
    a,b=[rng.normal(size=(16,16))+1j*rng.normal(size=(16,16)) for _ in range(2)]
    check(v+": Tr a theta(b) = Tr a conj(Tr b)",abs(np.trace(X(a)@Y(th(b)))-np.trace(a)*np.conj(np.trace(b)))<1e-9)
n7=unit7(); D=n7[3]-1j*n7[4]
# star: unit 0 with z neighbours, each neighbour turned by its own angle about the axis of the charge
def star(z,r,angles):
    s=Sys([m[:6,:6] for m in n7],z+1); g=lambda u,a,b:s.e[u][a]@s.e[u][b]-s.e[u][b]@s.e[u][a]; Xs=0
    for y in range(1,z+1):
        c,q=np.cos(angles[y-1]),np.sin(angles[y-1]); m=list(s.e[y]); m[3],m[4]=c*s.e[y][3]+q*s.e[y][4],c*s.e[y][4]-q*s.e[y][3]
        for a in (3,4):
            for b in range(5):
                if b!=a: Xs=Xs+(1. if b>2 else r)*(g(0,a,b)@(m[a]@m[b]-m[b]@m[a]))
    return eigsh(Xs,k=1,which="LA",tol=1e-8)[0][0]
for z in (2,4):
    for r in (0,.3,.7,1):
        v0=star(z,r,np.zeros(z)); v1=star(z,r,rng.uniform(-3,3,z)); check("star, %d neighbours, r=%.1f: at most 2z+3r"%(z,r),max(v0,v1)<2*z+3*r+1e-7,"%.4f turned %.4f bound %.2f"%(v0,v1,2*z+3*r))
v0=star(4,1,np.zeros(4)); check("star: 2z+r would be too small for r=1",v0>2*4+1,"%.4f"%v0,control=True)
def pairstar(z):
    s=Sys([m[:6,:6] for m in n7],z+1); return eigsh(sum(s.e[0][a]@s.e[y][a] for a in (3,4) for y in range(1,z+1)),k=1,which="LA",tol=1e-9)[0][0]
for z in (2,3,4): v=pairstar(z); check("pair star with %d neighbours: (z(z+1))^(1/2)"%z,abs(v-(z*(z+1))**.5)<1e-6,"%.5f"%v)
check("upper constant 42^(1/2)/12 < .5401",42**.5/12<.5401,"%.6f"%(42**.5/12))
finish()
