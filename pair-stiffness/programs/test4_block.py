"""Test 4. A second computation of the constants J_0 and Delta of a block, written independently of test3a and by another method:
the operator h_b = -P T (k+k')^{-1} T P of two neighbouring blocks is computed on the four product states of the kernel by solving
Sylvester equations k Y + Y k' = T(f f'), and J_0, Delta are read off from its matrix, in the ORIGINAL labelling of the model.
It also checks that h_b has the form (3.5) with the same sign on every bond, and the sign rule (3.2) for the pair amplitudes.
Cases: the main example, and the control in which the contact goes through the apex only (Delta > 1)."""
import sys, numpy as np
from scipy.linalg import solve_sylvester, eigh
S=5; NM=10                                   # mode = x + 5*spin, bit = occupation
states=np.arange(1<<NM); pop=np.array([bin(x).count('1') for x in states]); sec=[states[pop==n] for n in range(NM+1)]; pos=np.zeros(1<<NM,int)
for q in sec: pos[q]=np.arange(len(q))
def lower(m,n):                              # c_m from the sector n to the sector n-1, dense
    M=np.zeros((len(sec[n-1]),len(sec[n])))
    for j,x in enumerate(sec[n]):
        if x>>m&1: M[pos[x^(1<<m)],j]=(-1)**bin(x>>(m+1)).count('1')
    return M
def hop(tp):
    T=np.zeros((S,S))
    for x,y,v in ((0,1,1.),(0,3,1.),(1,3,tp),(0,2,-1.),(0,4,-1.),(2,4,-tp)): T[x,y]=T[y,x]=v
    return T
def constants(tp,U,om):
    T=hop(tp); c={n:[lower(m,n) for m in range(NM)] for n in range(1,NM+1)}; K={}
    for n in range(3,8):
        k=np.diag([sum(U*((x>>s&1)-.5)*((x>>(s+S)&1)-.5) for s in range(S)) for x in sec[n]])
        for s in (0,S):
            for x in range(S):
                for y in range(S):
                    if T[x,y]: k=k-T[x,y]*c[n][x+s].T@c[n][y+s]
        K[n]=k
    e4,u4=eigh(K[4]); e6,u6=eigh(K[6]); assert abs(e4[0]-e6[0])<1e-9 and e4[1]-e4[0]>1e-3 and e6[1]-e6[0]>1e-3
    e0=e4[0]; f={4:u4[:,0],6:u6[:,0]}
    D=lambda v:sum((c[5][x]@(c[6][y]@v)) for x,y in ((1+S,3),(3+S,1),(2+S,4),(4+S,2)))
    if f[4]@D(f[6])<0: f[4]=-f[4]            # (H3): <f_-,D f_+> > 0
    a={n:[sum(om[x]*c[n][x+s] for x in range(S)) for s in (0,S)] for n in range(4,8)}
    gap=min(min(eigh(K[n],eigvals_only=True)[0] for n in (3,5,7)),e4[1],e6[1])-e0
    def TT(n,m):                              # T (f_n x f_m), dictionary {(n',m'): matrix}; block operators Y x 1 and Pi x Y
        out={(n+1,m-1):0,(n-1,m+1):0}
        for s in (0,1):
            out[n+1,m-1]=out[n+1,m-1]-np.outer((-1)**n*a[n+1][s].T@f[n],a[m][s]@f[m])        # a^*_B a_B' = a^* Pi x a
            out[n-1,m+1]=out[n-1,m+1]-np.outer((-1)**(n-1)*a[n][s]@f[n],a[m+1][s].T@f[m])     # a^*_B' a_B = Pi a x a^*
        return out
    basis=[(6,6),(6,4),(4,6),(4,4)]; W=[TT(*b) for b in basis]; h=np.zeros((4,4))
    Y=[{q:solve_sylvester(K[q[0]]-e0*np.eye(len(K[q[0]])),K[q[1]]-e0*np.eye(len(K[q[1]])),M) for q,M in w.items()} for w in W]
    for i in range(4):
        for j in range(4): h[i,j]=-sum(np.sum(W[i][q]*Y[j][q]) for q in W[i] if q in Y[j])
    J=-2*h[1,2]; JD=2*(h[0,0]-h[1,1]); const=(h[0,0]+h[1,1])/2
    S1=np.array([[0,.5],[.5,0]]); S2i=np.array([[0,.5],[-.5,0]]); S3=np.diag([.5,-.5])         # S2 = -i S2i
    model=-(J*(np.kron(S1,S1)-np.kron(S2i,S2i))-JD*np.kron(S3,S3))+const*np.eye(4)
    rho=lambda s,t,y:f[4]@(a[5][s]@np.linalg.solve(K[5]-e0*np.eye(252)+y*np.eye(252),a[6][t]@f[6]))
    rhp=lambda s,t,y:f[6]@(a[6][s].T@np.linalg.solve(K[5]-e0*np.eye(252)+y*np.eye(252),a[5][t].T@f[4]))
    sign=max(abs(rho(s,t,y)+rhp(s,t,y)) for s in (0,1) for t in (0,1) for y in (0.,.3)); trip=max(abs(rho(s,s,0.)) for s in (0,1)); anti=abs(rho(0,1,0.)+rho(1,0,0.))
    return gap,J,JD/J,abs(h-model).max(),max(sign,trip,anti)
ok=True
for name,om,J0,De in (('main example, contact orbital (1,1/2,1/2,1/2,1/2)',[1,.5,.5,.5,.5],17.631797,.977148),('control, contact through the apex only (1,0,0,0,0)',[1.,0,0,0,0],None,None)):
    g,J,d,err,sg=constants(.365,1.2,om)
    print(f"{name}: Gamma={g:.6f} J_0={J:.6f} Delta={d:.6f}; h_b has the form (3.5): {err<1e-9*max(1,J)}; amplitudes satisfy (3.2): {sg<1e-9}")
    ok=ok and err<1e-9*max(1,J) and sg<1e-9 and J>0 and (abs(J-J0)+abs(d-De)<2e-6 if J0 else d>1.0075)
print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
