# FLOATING POINT. Independent tests for the order along the field, written from the statements.
# (1) measurement inequality on the ring of 6 sites with a flux: as an operator inequality, so for EVERY state, by exact evolution.
# (2) infrared bound in a straight field, square x ring of 4, V/2 particles.
# Controls that must fail: gain times 3 in (1) (the ring is one-dimensional, so the margin is wide), no measuring cost in (1), a bound 3 times stronger in (2).
import sys, resource, numpy as np
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 3); part=sys.argv[2] if len(sys.argv)>2 else 'all'
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>280: print('STOP memory',m); sys.exit(3)
    return m
V=6; d=2**V; sm1=np.array([[0,0],[1.,0]])                                     # basis (full, empty): S^- removes a particle
def site(o,x): return np.kron(np.kron(np.eye(2**x),o),np.eye(2**(V-1-x)))
Sm=[site(sm1,x) for x in range(V)]; Sp=[m.T for m in Sm]
def hmat(A):
    h=np.zeros((V,V),complex)
    for x in range(V): y=(x+1)%V; h[x,y]+=np.exp(1j*A[x]); h[y,x]+=np.exp(-1j*A[x])
    return h
def ham(h): return -sum(h[x,y]*Sp[x]@Sm[y] for x in range(V) for y in range(V) if h[x,y]!=0)
def herm(f,h): w,U=np.linalg.eigh(h); return (U*f(w))@U.conj().T
def anti(M): return sum(M[y,x]*.5*(Sm[x]@Sp[y]+Sp[y]@Sm[x]) for x in range(V) for y in range(V) if abs(M[y,x])>1e-15)   # tr C M, C(x,y)=<{S-_x,S+_y}>/2
E0=np.linalg.eigvalsh(ham(hmat(np.zeros(V))))[0]; com=lambda a,b:a@b-b@a
def rhs(A,Gam,Th,s,gain=1.,cost=1.,n=8):
    h=hmat(A); D=2*np.eye(V)-h; g=np.real(np.diag(Gam)); lam=lambda q:q*g/2; L=np.linalg.cholesky(Gam.T)         # sum_xy Gam_xy S-_y.S+_x = sum_j L_j . L_j^*
    Ls=[sum(L[y,j]*Sm[y] for y in range(V)) for j in range(V)]
    def Gen(O): return -.25*sum(com(l,com(l.conj().T,O))+com(l.conj().T,com(l,O)) for l in Ls)
    IG=np.linalg.inv(Gam); inv=0.; Q=np.zeros((d,d),complex); hs=s/n; I=np.zeros((V,V),complex); t=lambda x:.5*sum((h[x,y]*Sp[x]@Sm[y]+h[y,x]*Sp[y]@Sm[x]) for y in range(V) if y!=x and h[x,y]!=0)
    def dens(q):                                                                 # operator at time q, before evolution; R by the exact integral of Theta e^lambda
        el=np.exp(lam(q)); Int=Th@np.diag(np.where(g>0,(el-1)/(g/2),q)); R=np.eye(V)-Int; M=Th.conj().T@D@R
        B=np.diag(1/el)@(0*M)+M@np.diag(1/el); O=gain*(anti(B)+anti(B).conj().T)
        return O-cost*sum(g[x]*t(x) for x in range(V)), -.5*np.trace(Th.conj().T@D@Th@IG).real
    def ev(O,tau,k=3):                                                           # exp(tau Gen) O by Taylor steps
        for _ in range(k):
            T=O; S=O
            for j in range(1,7): T=Gen(T)*(tau/k)/j; S=S+T
            O=S
        return O
    X,W=np.polynomial.legendre.leggauss(3)
    for a,w in zip(X,W): q=s*(a+1)/2; O,c=dens(q); Q+=w*s/2*(ev(O,s-q)+c*np.eye(d))
    return h,Q
if part in('all','measure'):
    worst=9; c1=c2=9
    for k in range(10):
        A=rng.uniform(-np.pi,np.pi,V)*(k%5>0); nu=10**rng.uniform(-1,.3); h=hmat(A); tau=rng.uniform(.1,.6); s=rng.uniform(.05,.8)*min(1,nu)
        Gam=herm(lambda w:((2+nu)**2-w**2)**-.5,h); Th=2*tau*herm(lambda w:1/(2-w+nu),h)
        if k%2: Z=rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)); Th=Th+.1*Z; P=np.array([[(x+y)%2==0 for x in range(V)] for y in range(V)]); Y=(Z@Z.conj().T)*P; Gam=Gam+.05*Y
        H=ham(h)-E0*np.eye(d); r=[np.linalg.eigvalsh(H-rhs(A,Gam,Th,s,*c)[1])[0] for c in((1,1),(3,1),(1,0))]; worst=min(worst,r[0]); c1=min(c1,r[1]); c2=min(c2,r[2]); mem()
    print('measurement inequality, ring of 6, all states, 10 cases: smallest eigenvalue %.5f >= 0; CONTROL gain x 3: %.4f < 0, CONTROL no measuring cost: %.4f < 0'%(worst,c1,c2)); assert worst>-1e-7 and c1<0 and c2<0
if part in('all','infrared'):
    sys.argv=['x','1','none']; sys.path.insert(0,__file__.rsplit('/',1)[0] if '/' in __file__ else '.'); from layers import Sys
    S=Sys(4,8); worst=9; ctl=0; km=0; n=0; bits=np.array([x for x in range(1<<16) if bin(x).count('1')==8])
    for k in range(5):
        a=rng.uniform(-np.pi,np.pi,4)*(k>0); A=np.concatenate([np.tile(a,4),np.zeros(16)]); E,g,psi=S.E(A,True); occ=((bits[None]>>np.arange(16)[:,None])&1)
        full={N:np.array([x for x in range(1<<16) if bin(x).count('1')==N]) for N in(7,9)}
        S7,S9=Sys(4,7),Sys(4,9); C=None
        low=np.zeros((16,len(full[7])),complex); up=np.zeros((16,len(full[9])),complex)
        for x in range(16):
            m=occ[x]==1; low[x][np.searchsorted(full[7],bits[m]^(1<<x))]=psi[m]; up[x][np.searchsorted(full[9],bits[~m]^(1<<x))]=psi[~m]     # S-_x psi, S+_x psi
        def Hv(T,v):
            r=np.zeros_like(v)
            for b in range(32): p=np.exp(1j*A[b]); np.add.at(r,T.I[b],-p*v[T.J[b]]); np.add.at(r,T.J[b],-p.conj()*v[T.I[b]])
            return r
        for t in range(16):
            f=rng.normal(size=4)+1j*rng.normal(size=4); f/=np.linalg.norm(f); p=2*np.pi*(1+t%3)/4; v=np.array([f[x%4]*np.exp(1j*p*(x//4))/2 for x in range(16)])
            Y7=v.conj()@low; Y9=v@up; Cv=.5*(np.vdot(Y7,Y7)+np.vdot(Y9,Y9)).real; K=(np.vdot(Y7,Hv(S7,Y7)-E*Y7)+np.vdot(Y9,Hv(S9,Y9)-E*Y9)).real; e=2-2*np.cos(p); km=max(km,K); n+=1
            worst=min(worst,.5*(K/e)**.5-Cv); ctl+=(Cv>.5*(K/e)**.5/3)
    lim=6**.5+4                                                                 # four neighbours here: sqrt(2*3) and 4*2/2
    print('infrared bound in straight fields, %d functions: smallest bound - C %.4f >= 0, largest K %.3f <= %.3f; CONTROL 3 times stronger fails %d times'%(n,worst,km,lim,ctl)); assert worst>=0 and km<=lim and ctl>0
print('peak MB %.0f'%mem()); print('RESULT: all passed')
