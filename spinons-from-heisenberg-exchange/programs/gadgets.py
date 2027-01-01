# Steps of the reduction, exact where dyadic: (B1) split with chirality, (B2) order four with overlapping swaps, (B3) tetrahedron with two real spins
import numpy as np, itertools, resource, sys
I=np.eye(2);X=np.array([[0,1.],[1,0]]);Z=np.diag([1.,-1]);Y=np.array([[0,-1j],[1j,0]])
def kr(*a):
    r=np.eye(1)
    for m in a: r=np.kron(r,m)
    return r
def op(n,d):
    return kr(*[d.get(i,I) for i in range(n)])
def swap(n,i,j): return .5*(np.eye(2**n)+sum((op(n,{i:s,j:s}) for s in (X,Y,Z))).real)
res=[]
def ck(name,ok,want=True): res.append(ok==want); print(('ok  ' if ok==want else 'BAD ')+name+('' if want else '  (control, must fail)'))
# B1: qubit 0, spins 1,2,3
P12,P23,P13=swap(4,1,2),swap(4,2,3),swap(4,1,3); x=op(4,{0:X}); z=op(4,{0:Z}); y=op(4,{0:Y})
chi=sum(np.linalg.det(np.eye(3)[[a,b,c]])*op(4,{1:[X,Y,Z][a],2:[X,Y,Z][b],3:[X,Y,Z][c]}) for a,b,c in itertools.permutations(range(3)))
c=P12@P23-P23@P12; k=(np.trace(c@chi.conj().T)/np.trace(chi@chi.conj().T))
ck('[P12,P23] = k chi, k=%s'%np.round(k,6),np.allclose(c,k*chi,atol=1e-14))
A=x@P12;B=z@P23
ck('A^2=B^2=1, (A-B)^2 = 2-{A,B}, {A,B} = %s Y chi'%np.round(-1j*k,6), np.allclose(A@A,np.eye(16)) and np.allclose(B@B,np.eye(16)) and np.allclose(A@B+B@A,-1j*k*(y@chi)))
ck('C+C^-1 = P12+P23+P13-1', np.allclose(P12@P23@P12@P23+P23@P12@P23@P12,P12+P23+P13-np.eye(16)))
ck('chirality x Y is not an involution',np.allclose((y@chi)@(y@chi)/np.trace((y@chi)@(y@chi)).real*16,np.eye(16)),False)
# B2: spectators: qubits 0,1, spins 2,3,4 ; t1: Z0 X1 P23 , t2: X0 1 P34, letters padded to four
n=5; Id=np.eye(32)
S12,S23,S13=swap(n,2,3),swap(n,3,4),swap(n,2,4)
t1=[op(n,{0:Z}),op(n,{1:X}),S12,Id]; t2=[op(n,{0:X}),Id,S23,Id]
def eff(ts,gs,kap,drop=None):
    meds=[]
    for t,g,kp in zip(ts,gs,kap):
        for e in itertools.product((1,-1),repeat=3):
            if np.prod(e)==kp: meds.append(g*sum(ei*s for ei,s in zip(e+(1,),t)))
    if drop is not None: meds.pop(drop)
    M=meds; N=len(M)
    # states labelled by set of flipped mediators; V flips one; exact dyadic words of length 2 and 4
    H2=-sum(m@m for m in M)
    H4=np.zeros((32,32))
    for a in range(N):
        for b in range(N):
            if a==b: continue
            H4-= .5*(M[b]@M[a]@M[b]@M[a]+M[a]@M[b]@M[b]@M[a])      # a, then ab, back to one flipped, back: energies 1,2,1
    H4+= sum(m@m for m in M)@sum(m@m for m in M)                    # Bloch: + P V R^2 V P V R V P
    return H2,H4
def tr0(h): return h-np.trace(h)/32*Id
g1,g2=1.,2.
H2,H4=eff([t1,t2],[g1,g2],[1,-1])
s1=t1[0]@t1[1]@t1[2]; s2=t2[0]@t2[2]
ck('order 2 scalar',np.array_equal(tr0(H2),0*Id))
extra=-8*g1**2*g2**2*(S12+S23+S13-Id)
want=96*(g1**4*s1-g2**4*s2)+extra
ck('order 4 = 96 kappa g^4 sigma - 8 g^2 g\'^2 (three swaps) + scalar, exactly',np.array_equal(tr0(H4),tr0(want)))
ck('order 4 without the extra swaps',np.allclose(tr0(H4),tr0(want-extra)),False)
ck('order 2 scalar with one mediator missing',np.allclose(tr0(eff([t1,t2],[g1,g2],[1,-1],drop=2)[0]),0),False)
# full formal check of the word formula on a smaller gadget by diagonalisation: one t, l=2 letters with swap P12 and Z0 P34-type overlap
# B3: tetrahedra a (spins 0-3), b (4-7), real spins 8,9,10 ; a couples to (8,9), b to (9,10), link a-b; order 1 and 2
n=11; D=2**n
import scipy.sparse as sp
def sop(d):
    r=sp.identity(1,format='csr')
    for i in range(n): r=sp.kron(r,sp.csr_matrix(d.get(i,I)),format='csr')
    return r
def dot(i,j): return .25*sum(sop({i:s,j:s}) for s in (X,Y,Z)).real.tocsr()
K=sum((1.5*sp.identity(D)+sum(dot(i+o,j+o) for i in range(4) for j in range(i))) for o in (0,4)).tocsr()
# singlet basis of one tetrahedron in which S1.S2 = -1/4+Z/2 and S1.S3 = -1/4 + u2.(X,Z)/2
def d4(i,j): return .25*sum(kr(*[s if q in (i,j) else I for q in range(4)]) for s in (X,Y,Z)).real
k4=1.5*np.eye(16)+sum(d4(i,j) for i in range(4) for j in range(i)); w,v=np.linalg.eigh(k4); B0=v[:,:2]
w,u=np.linalg.eigh(B0.T@d4(0,1)@B0); B0=B0@u[:,::-1]
if (B0.T@d4(0,2)@B0)[0,1]<0: B0[:,1]*=-1
U=np.array([[0,1],[3**.5/2,-.5],[-3**.5/2,-.5]]); e=np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
ck('singlet basis',np.allclose(B0.T@d4(0,2)@B0,-.25*np.eye(2)+.5*(U[1,0]*X+U[1,1]*Z)) and np.allclose(B0.T@d4(0,3)@B0,-.25*np.eye(2)+.5*(U[2,0]*X+U[2,1]*Z)))
W=sp.csr_matrix(np.kron(np.kron(B0,B0),np.eye(8)))      # low space: pseudospins a,b and spins 8,9,10 (order a,b,8,9,10)
def attach(o,i,j,M,c0):    # term M.tau S_i.S_j ; couplings >= 0 ; returns V, direct bond, inner bonds
    x=np.sqrt(c0-U@M); J=x@e; J=J-J.min()
    V=sum(J[k]*(dot(o+k,i)+dot(o+k,j)) for k in range(4))
    f=-.75*M; a=(4/3)*U@f; a=a-a.min()
    return V, 2*c0*dot(i,j), a[0]*dot(o,o+1)+a[1]*dot(o,o+2)+a[2]*dot(o,o+3), J.min()
Ma,Mb=np.array([.7,0]),np.array([0,-.5])
Va,da,ia,ja=attach(0,8,9,Ma,1.);Vb,db,ib,jb=attach(4,9,10,Mb,.8)
link=2*3**.5*(dot(0,4)+dot(1,5))                         # -ZZ'+(Z+Z')/2-5/2
V1=Va+Vb+link; V2=da+db+ia+ib
def R(M): # K^-1 on states with K in {1,2}
    KM=K@M; # projectors by Lagrange on eigenvalues 1,2 (V1 W lies in K=1 and K=2)
    p1=2*M-KM; p2=KM-M
    return p1+.5*p2
VW=(V1@W).toarray(); KV=K@VW
ck('V1 W lies in K=1 and K=2',np.allclose(K@KV-3*KV+2*VW,0,atol=1e-11)); ck('order 1 vanishes',np.allclose(W.T@VW,0,atol=1e-12))
h2=W.T@(V2@W).toarray()-VW.T@R(VW)
sd=lambda i,j:.25*sum(op(5,{i:s,j:s}) for s in (X,Y,Z)).real
ta=lambda m,q:m[0]*op(5,{q:X})+m[1]*op(5,{q:Z})
want=ta(Ma,0)@sd(2,3)+ta(Mb,1)@sd(3,4)-op(5,{0:Z,1:Z})+.5*(op(5,{0:Z})+op(5,{1:Z}))
ck('order 2 = M.tau_a S8.S9 + M\'.tau_b S9.S10 + link + scalar (residual %.1e)'%np.abs(tr0(h2)-tr0(want)).max(),np.allclose(tr0(h2),tr0(want),atol=1e-11))
h2b=h2-W.T@((da+db)@W).toarray()
ck('without the direct bonds S8.S9, S9.S10',np.allclose(tr0(h2b),tr0(want),atol=1e-6),False)
print('smallest couplings',ja,jb)
import scipy.sparse.linalg as sl
ev0=np.linalg.eigvalsh(tr0(want)); 
for lam in (.04,.02,.01):
    ev=np.sort(sl.eigsh(K+lam*V1+lam**2*V2,k=36,sigma=-.5,which='LM',return_eigenvectors=False))
    lo=ev[:32]; lo=lo-lo.mean(); print('lambda',lam,'max |E/lam^2 - h2| / lam = %.3f'%(np.abs(lo/lam**2-ev0).max()/lam),' next level at %.3f'%(ev[32]-ev[0]))
print('ALL OK' if all(res) else 'SOME BAD',len(res),'checks, peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
