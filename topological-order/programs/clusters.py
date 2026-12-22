# Diagonalisation of the Heisenberg Hamiltonian at finite lambda: two tetrahedra, one cell of 16 spins, four cells of the four-qubit model.
# Shares no code with constant_exact.py. Wrong variants are marked "control".
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, sys
def heis(n,bonds):
    st=[x for x in range(1<<n) if bin(x).count("1")==n//2]; ix={x:i for i,x in enumerate(st)}; st=np.array(st)
    loc=np.full(1<<n,-1); loc[st]=np.arange(len(st)); R=[];C=[];D=[]; diag=np.zeros(len(st))
    for (i,j),J in bonds.items():
        same=((st>>i)&1)==((st>>j)&1); diag+=np.where(same,J/4,-J/4)
        t=np.nonzero(~same)[0]; R.append(loc[st[t]^((1<<i)|(1<<j))]); C.append(t); D.append(np.full(len(t),J/2))
    m=len(st); return sp.csr_matrix((np.concatenate(D),(np.concatenate(R),np.concatenate(C))),shape=(m,m))+sp.diags(diag)
def add(b,i,j,J): k=(min(i,j),max(i,j)); b[k]=b.get(k,0)+J
def model(ntet,zl,xl,lam,field,xbad=0):   # field: coefficient f, added -2 f lam^2 S1.S2 on each tetrahedron; xl,zl: lists (t,t',strength of the pseudospin link)
    b={}
    for t in range(ntet):
        for i,j in itertools.combinations(range(4),2): add(b,4*t+i,4*t+j,1.0)
        add(b,4*t,4*t+1,-2*field[t]*lam**2)
    for t,u,g in zl:
        for i in (0,1): add(b,4*t+i,4*u+i,lam*np.sqrt(12*g))
    for t,u,g in xl:
        r=2*lam*np.sqrt(g)
        if xbad==1: L=[(0,0,1),(2,2,1),(3,3,1),(2,3,-1),(3,2,-1)]
        elif xbad==2: L=[(0,2,1),(0,3,-1),(2,0,1),(3,0,-1)]                       # signed form
        else: L=[(0,0,2),(0,1,1),(1,0,1),(0,2,2),(2,0,2)]                          # antiferromagnetic form of the text: 4,2,2,4,4
        for i,j,e in L: add(b,4*t+i,4*u+j,e*r)
    return b
# pseudospin reference by plain 2x2 matrices
X=np.array([[0,1.],[1,0]]); Z=np.diag([1.,-1.]); I=np.eye(2)
def ps(n,d):
    M=np.array([[1.]]); 
    for q in range(n): M=np.kron(M,d.get(q,I))
    return M
def ref(n,zl,xl):
    return -sum(g*ps(n,{t:Z,u:Z}) for t,u,g in zl)-sum(g*ps(n,{t:X,u:X}) for t,u,g in xl) if zl or xl else 0
def cons(ntet,zl,xl,field,lam): # e0 per tetrahedron -3/2; constants -5/2 g (Z), -2 g (X) and the field term -2f(-1/4)
    return -1.5*ntet+lam**2*(-2.5*sum(g for *_,g in zl)-2*sum(g for *_,g in xl)+0.5*sum(field))
print("B1 two tetrahedra, full 8-spin diagonalisation: max |E_i - const - lam^2 e_i|/lam^3 for the four lowest levels")
for name,zl,xl,bad in (("Z-link",[(0,1,1.)],[],0),("X-link, antiferromagnetic form",[],[(0,1,1.)],0),("X-link, signed form",[],[(0,1,1.)],2),("X-link wrong bonds (control)",[],[(0,1,1.)],1)):
    out=[]
    for lam in (0.08,0.04,0.02,0.01):
        E=np.linalg.eigvalsh(heis(8,model(2,zl,xl,lam,[.5,.5],bad)).toarray())[:4]
        e=np.linalg.eigvalsh(ref(2,zl,xl)); out.append(abs(E-cons(2,zl,xl,[.5,.5],lam)-lam**2*e).max()/lam**3)
    print("  %-30s"%name," ".join("%9.3f"%x for x in out),"(bounded = pass, growth like 1/lam = fail)")
# B2: the 16-spin cell: X-links 12,34; Z-links 13,24 (qubits 0..3)
zl=[(0,2,1.),(1,3,1.)]; xl=[(0,1,1.),(2,3,1.)]; e=np.linalg.eigvalsh(ref(4,zl,xl))
J=model(4,zl,xl,.01,[1.]*4); print("B2 all couplings of the cell antiferromagnetic:",min(J.values())>0,"; number of bonds",len(J)); print("B2 cell levels expected",sorted(set(np.round(e,6))))
def singlets16():  # product basis of the 16 states (singlet pairs) on 4 tetrahedra, S^z=0 sector
    a=np.zeros(16); b=np.zeros(16)
    for x,y in ((1,2),(2,1)):
        for p,q in ((1,2),(2,1)): a[x|(p<<2)]+=(1 if x==1 else -1)*(1 if p==1 else -1)
    for x,y in ((1,4),(4,1)):
        for p in (2,8): b[x|p]+=(1 if x==1 else -1)*(1 if p==2 else -1)
    return np.linalg.qr(np.array([a,b]).T)[0]
q=singlets16(); st=np.array([x for x in range(1<<16) if bin(x).count("1")==8]); cols=[]
for t in itertools.product((0,1),repeat=4):
    v=np.ones(len(st))
    for k in range(4): v=v*q[(st>>(4*k))&15,t[k]]
    cols.append(v)
V0=np.array(cols).T
for f,lab in ((1.0,"field cancelled"),(0.0,"no in-tetrahedron correction (control)")):
    for lam in (0.02,0.01,0.005):
        H=heis(16,model(4,zl,xl,lam,[f]*4)).tocsr(); B=np.linalg.qr(V0)[0]; W=B
        for it in range(9):
            W=H@W; W-=B@(B.T@W); W-=B@(B.T@W); W=np.linalg.qr(W)[0]; B=np.hstack([B,W])
        E=np.linalg.eigvalsh(B.T@(H@B))[:16]; e16=(E-cons(4,zl,xl,[f]*4,lam))/lam**2
        print("  %-40s lam=%.3f doublet %.5f %.5f next %.5f  max|dev|/lam = %.3f"%(lab,lam,e16[0],e16[1],e16[2],abs(e16-e).max()/lam))
# B3: four cells around a square, 16 qubits, H=sum H_c - s sum links; splitting between W=+1 and W=-1
def qub(terms,n=16):
    N=1<<n; idx=np.arange(N); R=[];D=np.zeros(N)
    H=sp.csr_matrix((N,N))
    for c,xm,zm in terms:
        sg=1-2*(np.array([bin(k).count("1")&1 for k in range(1<<16)])[idx&zm]) if zm else np.ones(N)
        H=H+sp.csr_matrix((c*sg,(idx^xm,idx)),shape=(N,N))
    return H
cell=lambda c:[(-1,(1<<4*c)|(1<<4*c+1),0),(-1,(1<<4*c+2)|(1<<4*c+3),0),(-1,0,(1<<4*c)|(1<<4*c+2)),(-1,0,(1<<4*c+1)|(1<<4*c+3))]
def square(pairs,s):  # pairs: for each cell the two qubits (1..4) whose X go to the previous and next cell of the square
    t=sum((cell(c) for c in range(4)),[])
    for c in range(4): d=(c+1)%4; t.append((-s,(1<<4*c+pairs[c][1]-1)|(1<<4*d+pairs[d][0]-1),0))
    return qub(t)
def split(pairs,s):   # lowest energy in each sector of the conserved W = product of X_L=X1X3 over the four cells (penalty 3 on the other sector); random start, two seeds
    H=square(pairs,s); w=sum(((1<<4*c)|(1<<4*c+2)) for c in range(4)); W=qub([(1.,w,0)]); assert abs(H@W-W@H).max()<1e-12; r=[]
    for sg in (1,-1):
        v=[sl.eigsh(H-1.5*sg*W,k=1,which="SA",ncv=60,tol=1e-14,maxiter=9000,v0=np.random.default_rng(q).normal(size=1<<16))[0][0]+1.5 for q in (1,2)]
        assert abs(v[0]-v[1])<1e-9; r.append(v[0])
    return (r[1]-r[0])/s**4
print("B3 (E(W=-1)-E(W=+1))/s^4; expected 2c + O(s^2) = 5.35992 for the X-square, 0 for a Z-square travelled by X-links")
for lab,p in (("X-square: qubit pairs (3,1),(3,1),(2,4),(2,4)",[(3,1),(3,1),(2,4),(2,4)]),("Z-square by X-links: (4,3),(2,1),(1,2),(3,4)",[(4,3),(2,1),(1,2),(3,4)]),("control: down and left exchanged, (1,4),(1,4),(3,2),(3,2)",[(1,4),(1,4),(3,2),(3,2)])):
    print("  %-60s"%lab," ".join("s=%.2f: %.6f"%(s,split(p,s)) for s in (0.2,0.1,0.05)))
