# Appendix A.6 on random fields, double precision: the feedback identities and the noise bound on a torus with L = 4, the generator on a bond, the star over all weights.
import numpy as np
from numpy.linalg import eigh,inv,norm,eigvalsh
rng=np.random.default_rng(7)
# (1) feedback Z=MWM: identities and the noise bound on a 4^3 torus with random phases and random admissible W
def lat(L,A=None):
    idx=lambda x:(x[0]%L)*L*L+(x[1]%L)*L+x[2]%L
    Ad=np.zeros((L**3,)*2,complex)
    for x in np.ndindex(L,L,L):
        for m in range(3):
            y=list(x); y[m]+=1; ph=np.exp(1j*(rng.uniform(-np.pi,np.pi) if A is None else A(x,m))); Ad[idx(x),idx(y)]+=ph; Ad[idx(y),idx(x)]+=ph.conjugate()
    return Ad
def sq(X): e,v=eigh(X); return (v*np.sqrt(np.maximum(e,0)))@v.conj().T
bad=0
for tr in range(6):
    L=4; f=[None,lambda x,m:.3*rng.normal(),lambda x,m:1.0*rng.normal()][tr%3]; Ad=lat(L,f); n=L**3; La=6*np.eye(n)-Ad
    W=rng.random(n)**(1+tr); lo=eigvalsh(np.diag(W**-.5)@La@np.diag(W**-.5))[0]; W*=lo*.999   # admissible, touching
    c1=.045; c0=1-6*c1; M=c0*np.eye(n)+c1*Ad; Z=M@np.diag(W)@M; w=np.diag(W**.5); Li=inv(La); ww=w@M@Li@M@w
    e,v=eigh(ww); fn=lambda g:(v*g(e))@v.conj().T
    V=lambda th:np.eye(n)-Li@M@w@fn(lambda e:(1-np.sqrt(1-th*e))/e)@w@M; Th=lambda th:.5*Li@M@w@fn(lambda e:(1-th*e)**-.5)@w@M
    th=.37; h=1e-5; d1=norm((V(th+h)-V(th-h))/(2*h)+Th(th)); d2=norm(Th(th).conj().T@La@V(th)-Z/2); d3=norm(Th(th).conj().T@La-.5*M@w@fn(lambda e:(1-th*e)**-.5)@w@M)
    U=La-th*Z; lhs=np.trace(inv(U)@Z).real; el,vl=eigh(La); F=((vl*((1-c1*el)**2/el/(1-th*(1-c1*el)**2)))@vl.conj().T).diagonal().real
    A0=lat(L,lambda x,m:0.); e0,v0=eigh(6*np.eye(n)-A0); 
    print('W max %.3f |dV+Th|=%.1e |Th*LV-Z/2|=%.1e |Th*L-..|=%.1e  max ww=%.4f  tr U^-1 Z=%.4f <= sum W F=%.4f  Z<=La: %.2e  noise int check %.1e'%(W.max(),d1,d2,d3,e.max(),lhs,(W*F).sum(),eigvalsh(La-Z)[0], abs(np.trace(Th(th).conj().T@La@Th(th)@inv(Z)).real-.25*lhs)))
# (2) generator on a bond: G B = -(gx+gy)/2 B + 2 g zz ; G zz = -(gx+gy) zz + g B
sp=np.array([[0,1],[0,0]],complex); sz=np.diag([.5,-.5]).astype(complex); I=np.eye(2)
Sp=[np.kron(sp,I),np.kron(I,sp)]; Sm=[a.conj().T for a in Sp]; Sz=[np.kron(sz,I),np.kron(I,sz)]
A=.83; gx,gy,g=.7,.4,.35; Ga=np.array([[gx,g*np.exp(1j*A)],[g*np.exp(-1j*A),gy]])
c=lambda a,b:a@b-b@a
G=lambda O:-.25*sum(Ga[x,y]*(c(Sm[y],c(Sp[x],O))+c(Sp[x],c(Sm[y],O))) for x in (0,1) for y in (0,1))
B=.5*(np.exp(1j*A)*Sp[0]@Sm[1]); B=B+B.conj().T; ZZ=Sz[0]@Sz[1]
print('bond generator:',norm(G(B)+(gx+gy)/2*B-2*g*ZZ),norm(G(ZZ)+(gx+gy)*ZZ-g*B))
# and with the Kraus map of Section 7: one round, small delta
from scipy.linalg import expm
sG=sq(Ga); d=1e-3
Lu=[sum(sG[u,x]*Sm[x] for x in (0,1)) for u in (0,1)]; Xs=[Y for Lk in Lu for Y in (Lk+Lk.conj().T,-1j*(Lk-Lk.conj().T))]
def rnd(O):
    for X in Xs: O=O-d/8*c(X,c(X,O))
    return O
print('round vs generator',norm((rnd(B)-B)/d-G(B)),norm((rnd(ZZ)-ZZ)/d-G(ZZ)))
# (3) star bound with arbitrary weights in [0,1]: maximum at full star?
def starop(om,nu,a,b,cc):  # a: both, b: only hop, cc: only zz
    n=a+b+cc; N=2**(n+1); ops=lambda m,i:np.kron(np.kron(np.eye(2**i),m),np.eye(2**(n-i)))
    H=np.zeros((N,N)); p=sp.real; z=sz.real
    for i in range(n):
        if i<a+b: H+=om*.5*(ops(p,0)@ops(p.T,i+1)+ops(p.T,0)@ops(p,i+1))
        if i<a or i>=a+b: H-=nu*ops(z,0)@ops(z,i+1)
    return eigvalsh(H)[-1]
from itertools import product
for om,nu in ((1,.0),(1,.5),(1,2.),(.2,1.),(.0,1.)):
    full=starop(om,nu,6,0,0); oth=max(starop(om,nu,a,b,k) for a,b,k in product(range(7),repeat=3) if a+b+k<=6)
    al=nu/(2*om) if om else 0; form=max([.5*om*max(al+np.sqrt(al**2*(2*m+1)**2+12-m*(m+1)) for m in (0,1,2)),1.5*nu])
    print('star om=%g nu=%g full=%.6f max over vertices=%.6f formula=%.6f'%(om,nu,full,oth,form))
print('RESULT six_identities done')
