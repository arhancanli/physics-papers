# floating point: all 256 levels of the spin Hamiltonian (1.3) (field m on Gamma_5) on the 2 x 2 torus against free fermions with the parity rule (4.2)
import numpy as np, itertools
s0=np.eye(2);sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1.,-1]).astype(complex)
G=[np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,s0),np.kron(sz,s0)]
Ar=(G[0]-1j*G[0]@G[4])/2**.5; Al=(G[1]+1j*G[1]@G[4])/2**.5; Au=G[2]; Ad=1j*G[3]@G[4]
L1=L2=2; N=L1*L2; ix=lambda x,y:(x%L1)+L1*(y%L2)
def site(M,i): return np.kron(np.kron(np.eye(4**i),M),np.eye(4**(N-1-i)))
def spin(m,J=None):
    H=np.zeros((4**N,4**N),complex)
    for x in range(L1):
        for y in range(L2):
            i=ix(x,y); H+=.5*m*site(G[4],i); jx=1 if J is None else J[(x,y,0)]; jy=1 if J is None else J[(x,y,1)]
            H+=.5*jx*site(Ar,i)@site(Al,ix(x+1,y))+.5*jy*site(Au,i)@site(Ad,ix(x,y+1))
    return H
AX=.5*np.array([[-1,1],[-1,1]]); AY=np.array([[0,1],[0,0.]]); Z=np.array([[0,1],[-1,0.]])
def pf_sign_levels(A):                        # levels E_k>=0 and the parity of the ground state of (i/4) sum A c c : sign Pf(A)
    n=len(A); w=np.linalg.eigvalsh(1j*A); E=np.sort(w)[n//2:]
    B=A.copy(); pf=1.                         # Pfaffian by elimination
    for k in range(0,n-1,2):
        p=k+1+np.argmax(np.abs(B[k,k+1:])); 
        if p!=k+1: B[[k+1,p]]=B[[p,k+1]]; B[:,[k+1,p]]=B[:,[p,k+1]]; pf=-pf
        if abs(B[k,k+1])<1e-13: return E,0
        pf*=B[k,k+1]
        for i in range(k+2,n):
            f=B[k,i]/B[k,k+1]; B[i,:]-=f*B[k+1,:]; B[:,i]-=f*B[:,k+1]
    return E,np.sign(pf)
def free(m):
    lev=[]
    for u in itertools.product((1,-1),repeat=2*N):
        A=np.zeros((2*N,2*N)); k=0
        for x in range(L1):
            for y in range(L2):
                i=ix(x,y); A[2*i:2*i+2,2*i:2*i+2]+=m*Z
                for M,j in ((AX,ix(x+1,y)),(AY,ix(x,y+1))): A[2*j:2*j+2,2*i:2*i+2]+=u[k]*M; A[2*i:2*i+2,2*j:2*j+2]-=u[k]*M.T; k+=1
        E,sg=pf_sign_levels(A); want=np.prod(u)
        for occ in itertools.product((0,1),repeat=N):      # vacuum parity: prod (i c d) = sign Pf up to a common sign, fixed below by m -> infinity: H=(m/2) i c d, vacuum i c d=-1
            par=PAR*sg*(-1)**sum(occ)
            if par==want: lev.append(sum(e*(o-.5) for e,o in zip(E,occ)))
    return np.sort(lev)
DIF={1:[],-1:[]}
for m in (0.7,1.0,1.6):
    H=spin(m); w=np.linalg.eigvalsh(H)
    for PAR in (1,-1):
        f=free(m)
        if len(f)%8==0 and len(f)==8*256: dif=np.abs(f[::8]-w).max(); DIF[PAR].append(dif); print("m",m,"parity rule with sign",PAR,"levels",len(f)//8,"max difference",dif)
V=np.linalg.multi_dot([site(G[4],ix(0,0)),site(G[4],ix(1,0))])       # product of on-site G5 over S = lower row: flips the y bonds that leave S
J={(x,y,d):1. for x in range(2) for y in range(2) for d in (0,1)}
for x in range(2): J[(x,0,1)]=-1.; J[(x,1,1)]=-1.
print("V_S H V_S = H with the bonds of the boundary of S reversed, error:",np.abs(V@spin(1.)@V-spin(1.,J)).max())
print("RESULT spin_levels:","EQUAL" if max(DIF[1])<1e-11 and min(DIF[-1])>.1 else "DIFFERENT")
