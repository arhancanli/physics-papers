# Theorem 3 with one quantum oscillator on a grid, and Theorem 1(b) for degenerate lowest levels, by exact diagonalisation on Fock space x boson space.
# No determinants, no histories, nothing imported from the other programs.  Controls that must fail: odd boson coupling, even M, repulsive triangle.
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(20270101)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
def modes(m):                       # annihilators on the full Fock space, Jordan-Wigner by Kronecker products
    a=np.array([[0,1],[0,0]],float); z=np.diag([1.,-1.]); I=np.eye(2); out=[]
    for j in range(m):
        M=np.eye(1)
        for i in range(m): M=np.kron(M, z if i<j else a if i==j else I)
        out.append(M)
    return out
def second(A,c):
    m=len(c); R=np.zeros(c[0].shape,complex)
    for i in range(m):
        X=sum(A[i,j]*c[j] for j in range(m)); R+=c[i].T@X
    return R
def randU(m):
    V=np.linalg.qr(rng.normal(size=(m,m))+1j*rng.normal(size=(m,m)))[0]
    J=np.kron(np.eye(m//2),np.array([[0,1],[-1,0]])); return V@J@V.T
def part(A,w,s): A=(A+A.conj().T)/2; return (A+s*(w@A.conj()@w.conj().T))/2     # s=+1 even, -1 odd
def rh(m): return rng.normal(size=(m,m))+1j*rng.normal(size=(m,m))
def grid(n,om,box):
    q=np.linspace(-box,box,n); d=q[1]-q[0]
    return q, np.diag(1/d**2+om**2*q**2/2)-np.diag(np.full(n-1,.5/d**2),1)-np.diag(np.full(n-1,.5/d**2),-1)
def th3(m,nq,kind,eps=0.):
    c=modes(m); F=2**m; w=randU(m); assert np.allclose(w@w.conj(),-np.eye(m))
    q,Hb=grid(nq,rng.uniform(.4,2),3.5); ev=lambda s=1.:s*part(rh(m),w,1)/np.sqrt(m); od=lambda s=1.:s*part(rh(m),w,-1)/np.sqrt(m)
    N=second(np.eye(m),c).real
    if kind=='class': h=[ev(),ev(1.2),ev(.2)]; E=[(ev(),rng.uniform(.2,1.5)) for _ in range(2)]; O=[(od(),rng.uniform(.2,1.5)) for _ in range(2)]
    elif kind=='little': h=[ev()+eps*od(),ev(1.2)+eps*od(1.2),ev(.2)]; E=[(ev()+eps*od(),1.) for _ in range(2)]; O=[(od()+eps*ev(),1.) for _ in range(2)]
    else: h=[ev(.3),od(3.),0*ev()]; E=[]; O=[]
    K0=second(h[0],c); K1=second(h[1],c); K2=second(h[2],c); S0=sum((-g*np.linalg.matrix_power(second(e,c),2) for e,g in E),np.zeros((F,F),complex)); S1=sum((g*np.linalg.matrix_power(second(o,c),2) for o,g in O),np.zeros((F,F),complex))
    mu=rng.uniform(-1.5,1.5)
    H=np.kron(Hb,np.eye(F)).astype(complex)
    for i,x in enumerate(q): H[i*F:(i+1)*F,i*F:(i+1)*F]+=K0+x*K1+x*x*K2+(1+.8*np.tanh(x))*S0+(1+.5*np.sin(x))*S1-mu*N
    e,v=np.linalg.eigh(H); v=v.reshape(nq,F,-1); Ds=sum(.5*c[i].T@sum(w[k,i]*c[k].T for k in range(m)) for i in range(m))
    DD=Ds@Ds.conj().T; best=0; neg=0; be=0
    for b in (.3,1.,4.,30.):
        p=np.exp(-b*(e-e[0])); p/=p.sum(); rho=np.einsum('iak,k,ibk->ab',v,p,v.conj(),optimize=True)
        av=lambda X: np.einsum('ab,ba->',rho,X).real
        d=av(DD)
        for t in range(14):
            for s in (-1,1):
                M=part(rh(m),w,s)
                if t%2: l,u=np.linalg.eigh(M); M=(u*np.sign(l))@u.conj().T
                X=second(M,c); nM=np.abs(np.linalg.eigvalsh(M)).max(); r=av(X@X)/(av(second(M@M,c))+2*nM**2*d)
                if s<0: best=max(best,r); neg+=r>1
                else: be=max(be,r)
    return best,neg,be
ok=True
for name,kind,m,nq,rep,eps in (('class',  'class',4,26,14,0),('class','class',6,12,4,0),('5% off','little',4,26,8,.05),('20% off','little',4,26,8,.2),('odd boson coupling (control)','broken',4,26,10,0)):
    R=[th3(m,nq,kind,eps) for _ in range(rep)]; b=max(r[0] for r in R); n=sum(r[1] for r in R)
    print(f'T3 {name:30s} m={m} grid={nq} models={rep}: largest quotient odd M {b:.3f}, above 1: {n} of {rep*56}; even M (control) {max(r[2] for r in R):.2f}',flush=True)
    if kind=='class': ok&=n==0
    if kind=='broken': ok&=n>0
# ---- Theorem 1(b) with a degenerate lowest level; one rotor boson that the symmetry moves together with the cells
def sector(m,N): return [s for s in itertools.combinations(range(m),N)]
def op1(A,S,idx):                  # c*Ac on a sector, by hand with signs
    D=np.zeros((len(S),len(S)),complex)
    for k,s in enumerate(S):
        for pos,j in enumerate(s):
            rest=s[:pos]+s[pos+1:]
            for i in np.nonzero(A[:,j])[0]:
                if i in rest: continue
                p2=sum(x<i for x in rest); D[idx[tuple(sorted(rest+(int(i),)))],k]+=A[i,j]*(-1)**(pos+p2)
    return D
def gam(u,S): return np.array([[np.linalg.det(u[np.ix_(a,b)]) for b in S] for a in S])
def th1(L,orb,N,model):
    m=L*orb*2; S=sector(m,N); idx={s:i for i,s in enumerate(S)}; sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1.+0j,-1])]; sy=1j*sig[1]
    cell=lambda x:np.diag((np.arange(L)==x).astype(float)); tx=np.array([[0,1],[1,0]]); tz=np.diag([1,-1])
    P=np.roll(np.eye(L),1,axis=0)
    Hx=[]; 
    for x in range(L):
        if model=='B': Hx.append(-sum(np.linalg.matrix_power(op1(np.kron(cell(x),np.kron(tx,s)),S,idx),2) for s in sig))
        else: Hx.append((4. if model=='repulsive' else -1.)*.5*np.linalg.matrix_power(op1(np.kron(cell(x),np.eye(2*orb)),S,idx),2))
    hop=-(P+P.T) if model=='repulsive' else np.zeros((L,L)); T=op1(np.kron(hop,np.eye(2*orb)),S,idx)
    nq=L; Hb=-.7*(np.roll(np.eye(nq),1,0)+np.roll(np.eye(nq),-1,0)); d=len(S)
    H=np.kron(Hb,np.eye(d)).astype(complex)
    for q in range(nq): H[q*d:q*d+d,q*d:q*d+d]+=T+sum(h*(1. if model=='repulsive' else 1+.6*(q==x)) for x,h in enumerate(Hx))
    e,v=np.linalg.eigh(H); deg=int((e<e[0]+1e-8).sum()); V=v[:,:deg]
    U=np.kron(np.eye(L),np.kron(tz if model=='B' else np.eye(orb),sy))      # U=wK
    ph=np.exp(.37j); gens=[np.kron(P,np.eye(2*orb)).astype(complex)*ph]; perm=[np.roll(np.eye(nq),1,axis=0)]
    for s in sig[:2]: gens.append(np.kron(np.eye(L*orb),np.cos(.4)*np.eye(2)-1j*np.sin(.4)*s)); perm.append(np.eye(nq))
    gens.append(np.kron(np.diag([1.]+[-1.]*(L-1)),np.eye(2*orb)).astype(complex) if model!='repulsive' else np.eye(m,dtype=complex)); perm.append(np.eye(nq))   # local sign, does not commute with the shift
    if orb==2: gens.append(np.kron(np.eye(L),np.kron(tx,np.eye(2))).astype(complex)); perm.append(np.eye(nq))
    G=[]; z=[]
    for u,p in zip(gens,perm):
        zz=np.trace(u.conj().T@(U@u.conj()@U.conj().T))/m; assert np.allclose(U@u.conj()@U.conj().T,zz*u); z.append(zz)
        g=np.kron(p,gam(u,S)); assert np.abs(g@H-H@g).max()<1e-9; G.append(V.conj().T@g@V)
    k=N//2; A=np.vstack([g-zz**(-k)*np.eye(deg) for g,zz in zip(G,z)]); sv=np.linalg.svd(A,compute_uv=False); mult=int((sv<1e-8).sum())
    r=[np.round(zz**(-k),3) for zz in z]; return deg,mult,r[-1].real if orb==2 else None
for L,orb,N,model in ((3,1,2,'A'),(3,1,4,'A'),(2,2,2,'B'),(3,2,2,'B'),(2,2,4,'B'),(2,2,6,'B'),(3,1,4,'repulsive')):
    deg,mult,r=th1(L,orb,N,model); print(f'T1b model {model:9s} cells={L} N={N}: lowest level {deg}-fold, forced character found {mult} times'+(f', exchange of the orbitals gives {r:+.0f}' if r else ''))
    ok&=(mult>=1)==(model!='repulsive') and deg>1 or (model=='B' and mult>=1)
print('ALL AS EXPECTED' if ok else 'PROBLEM','| peak %.0f MB'%peak())
