"""Test C, written for an internal check; no code shared with tests A and B. Floating point; not part of the proofs.
Two rotors per site on a ring of 4, |n| <= 3 or 4; the state is a matrix psi[configuration of layer 1, configuration of layer 2].
Relative and common twists, gaps for several charges (Q_1,Q_2), small U_c, random fields; controls: false versions of the statements must fail."""
import numpy as np, itertools, resource, sys
import scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator, eigsh
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    return m
bad=0
def need(name,cond):
    global bad
    print(('ok      ' if cond else 'FAILED  ')+name); bad+=not cond
L=4; bonds=[(x,(x+1)%L) for x in range(L)]
def layer(M,Q):
    c=np.array([k for k in itertools.product(range(-M,M+1),repeat=L) if sum(k)==Q]); idx={tuple(k):i for i,k in enumerate(c)}; T=[]
    for x,y in bonds:                                  # T raises n_x, lowers n_y : exp(i(th_x-th_y))
        r=[];s=[]
        for i,k in enumerate(c):
            k=k.copy(); k[x]+=1; k[y]-=1; j=idx.get(tuple(k))
            if j is not None: r.append(j); s.append(i)
        T.append(sp.csr_matrix((np.ones(len(r)),(r,s)),shape=(len(c),len(c))))
    return c,T
cache={}
def lay(M,Q):
    if (M,Q) not in cache: cache[(M,Q)]=layer(M,Q)
    return cache[(M,Q)]
def E(Uc,u,J,t1,t2,A1,A2,M=3,Q=(0,0),k=1):             # A1, A2 per bond; a=A1-A2
    c1,T1=lay(M,Q[0]); c2,T2=lay(M,Q[1]); n1,n2=len(c1),len(c2)
    D=np.zeros((n1,n2))
    for x in range(L): N=c1[:,x][:,None]+c2[:,x][None,:]; m=c1[:,x][:,None]-c2[:,x][None,:]; D+=Uc/2*N**2+u/8*m**2
    K1=sum(-t1/2*(np.exp(-1j*A1[b])*T1[b]+np.exp(1j*A1[b])*T1[b].T) for b in range(L)).tocsr()
    K2=sum(-t2/2*(np.exp(-1j*A2[b])*T2[b]+np.exp(1j*A2[b])*T2[b].T) for b in range(L)).tocsr(); K2T=K2.T.tocsr()
    T1h=[X.T.tocsr() for X in T1]; T2t=[X.T.tocsr() for X in T2]
    def mv(p):
        p=p.reshape(n1,n2); r=D*p+K1@p+(K2@p.T).T
        for b in range(L):                              # v_x conj(v_y): T_b on layer 1, T_b^+ on layer 2
            z=np.exp(-1j*(A1[b]-A2[b])); r=r-J/2*(z*((T2t[b]@(T1[b]@p).T).T)+np.conj(z)*((T2[b]@(T1h[b]@p).T).T))
        return r.ravel()
    op=LinearOperator((n1*n2,n1*n2),matvec=mv,dtype=complex); v0=np.exp(-D.ravel()/(Uc+u)).astype(complex)
    w=eigsh(op,k=k,which='SA',tol=1e-11,v0=v0,ncv=24 if k==1 else 40,return_eigenvectors=False); mem(); return np.sort(w)
U4=lambda p:np.full(L,p/L)
def G1(q,L=4): return np.mean(1/(1-q*np.cos(2*np.pi*np.arange(L)/L)))-1
qs=np.linspace(.01,.99,9801); kv=[q*np.exp(-G1(q))/(1+G1(q)/2) for q in qs]; i=int(np.argmax(kv)); kap,Gs=kv[i],G1(qs[i])
def low(u,J,phi):                                       # Theorem 1 for this ring with W = s l_1
    k=2*np.pi*np.arange(L)/L; e=2-2*np.cos(k+phi/L); l=e.min()
    return max(J*s/2*l*L-np.sqrt(J*u/2)*np.sum(np.sqrt(e)-np.sqrt(np.maximum(e-s*l,0))) for s in np.linspace(.002,1,500))
print(f"d=1, L=4: kappa={kap:.4f} G*={Gs:.4f}; threshold U_c/t>{4/kap:.3f}")
print("0. convergence in the cut of the charges, U_c=12 u=1 J=1 t=(.7,.3), twist (2,-.5):")
for M in (2,3,4): print("  M",M,E(12,1,1,.7,.3,U4(2),U4(-.5),M)[0])
print("1. (I)+(S)-type parameters: counterflow, net, sum and difference; bounds")
for Uc,u,J,t1,t2 in ((12,1,1,.7,.3),(20,.5,1,1,1),(11,.2,.5,.6,.4),(40,1,2,2,1)):
    t=t1+t2; lam=kap*Uc/(4*t); eps=Uc*Gs/2*L*lam**-L; E0=E(Uc,u,J,t1,t2,U4(0),U4(0))[0]; f=lambda a,b:E(Uc,u,J,t1,t2,U4(a),U4(b))[0]-E0
    cf=f(np.pi/2,-np.pi/2); cf2=f(np.pi/2+1.3,-np.pi/2+1.3); net=f(np.pi,np.pi); up=(J+t/4)*np.pi**2/2/L; lo=low(u,J,np.pi)
    g=[E(Uc,u,J,t1,t2,U4(0),U4(0),3,Q)[0]-E0 for Q in ((1,0),(0,1),(1,1),(2,-1))]
    b=Uc/2-2*t/kap; need(f"U_c={Uc} u={u} J={J} t=({t1},{t2}): relative twist pi {cf:.5f} in [{lo:.5f}, {up:.4f}]; with a common shift 1.3 it changes by {abs(cf2-cf):.2e}, common twist pi {net:.2e}, both <= {eps:.2e}",lo<=cf<=up and max(abs(cf2-cf),net)<=eps*1.0001)
    need(f"   gaps, charges (1,0),(0,1),(2,-1): {g[0]:.4f} {g[1]:.4f} {g[3]:.4f} >= {b:.4f}; (1,1): {g[2]:.4f} >= {2*b:.4f}",min(g[0],g[1],g[3])>=b and g[2]>=2*b)
    need(f"   controls: the lower bound with phi_1+phi_2 would need {lo:.4f} for the common twist; gap >= U_c/2 = {Uc/2}: both false, as they must be",net<lo and min(g)<Uc/2)
print("small U_c: Theorem 2.1 for any U_c; control: the upper bound without the terms t_i phi_i^2 is false")
false=0
for Uc,u,J,t1,t2 in ((1,1,1,1,1),(.3,2,.5,1,.2),(.05,.5,1,1,0)):
    E0=E(Uc,u,J,t1,t2,U4(0),U4(0),4)[0]; f=lambda a,b,M=4:E(Uc,u,J,t1,t2,U4(a),U4(b),M)[0]-E0
    for a,b in ((np.pi/2,-np.pi/2),(1,1),(2,1.5)):
        v=f(a,b); ph=a-b; up=(J*ph**2+t1*a*a+t2*b*b)/2/L; false+=v>J*ph**2/2/L+1e-9
        need(f"U_c={Uc} u={u} J={J} t=({t1},{t2}) twist ({a:.2f},{b:.2f}): {max(low(u,J,ph),0):.5f} <= {v:.5f} <= {up:.5f}",low(u,J,ph)<=v+1e-9 and v<=up)
need(f"control: (J/2)(phi_1-phi_2)^2/L alone is not an upper bound ({false} of 9 cases violate it)",false>0)
rng=np.random.default_rng(5); w=0
for _ in range(4):
    A1=rng.uniform(-3,3,L);A2=rng.uniform(-3,3,L); s=rng.uniform(1,3); w=max(w,abs(E(12,1,1,.5,.5,A1+s/L,A2+s/L)[0]-E(12,1,1,.5,.5,A1,A2)[0]))
need(f"random fields on both layers, common part changed: largest change {w:.2e} <= {12*Gs/2*L*(kap*3)**-L:.2e}",w<=12*Gs/2*L*(kap*3)**-L)
print("memory",round(mem()),"MB"); print("RESULT ok" if bad==0 else "RESULT failed"); sys.exit(bad!=0)
