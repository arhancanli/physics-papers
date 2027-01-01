#!/usr/bin/env python3
"""Electrons on four sites with real hopping and one on-site repulsion: the finite checks that belong to
the paper.  Written from the definitions there.  No number of the proof comes from here.
Parts 1 to 3 are exact (integers and Gaussian integers), parts 4 to 6 floating point, part 7 a count.
Run: python -I -B real_hopping.py      (about 10 s, below 200 MB)"""
import itertools, resource, sys
import numpy as np
rng=np.random.default_rng(5); bad=[]
def ok(name,cond,extra=""):
    print(("PASS " if cond else "FAIL ")+name+(" "+extra if extra else ""))
    if not cond: bad.append(name)
def fails(name,cond,extra=""): ok("control, must fail: "+name,not cond,extra)
n=4; D=4**n
a=np.array([[0,1],[0,0]],dtype=np.int64); z=np.diag([1,-1]).astype(np.int64); e=np.eye(2,dtype=np.int64)
def kron(L):
    M=np.eye(1,dtype=np.int64)
    for x in L: M=np.kron(M,x)
    return M
c=[kron([z]*m+[a]+[e]*(2*n-m-1)) for m in range(2*n)]           # c[2i+s], s=0 up, 1 down; real integer matrices
cd=[x.T for x in c]; I=np.eye(D,dtype=np.int64)
num=[cd[2*i]@c[2*i]+cd[2*i+1]@c[2*i+1] for i in range(n)]
sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]])]
S2=[[sum(sig[k][s,t]*(cd[2*i+s]@c[2*i+t]) for s in (0,1) for t in (0,1)) for k in range(3)] for i in range(n)]   # 2 S
def eta2(i):                                                    # 2 eta
    p=cd[2*i]@cd[2*i+1]; return [p+p.T,-1j*(p-p.T),num[i]-I]
E2=[eta2(i) for i in range(n)]
tau=[[S2[i][k]+E2[i][k] for k in range(3)] for i in range(n)]
P1=[I-(num[i]-I)@(num[i]-I) for i in range(n)]
P=P1[0]@P1[1]@P1[2]@P1[3]; idx=np.nonzero(np.diag(P))[0]
Nt=sum(num); par=np.diag(1-2*(np.diag(Nt)%2))
def chi8(i,j,k):                                                # 8 S_i.(S_j x S_k)
    return sum(s*S2[i][x]@S2[j][y]@S2[k][w] for x,y,w,s in [(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)])
def dot4(i,j): return sum(S2[i][k]@S2[j][k] for k in range(3))  # 4 S_i.S_j
def hop(t):                                                     # sum t_ij c*_i c_j + h.c., i<j, t complex allowed
    return sum(t[i,j]*sum(cd[2*i+s]@c[2*j+s] for s in (0,1))+np.conj(t[i,j])*sum(cd[2*j+s]@c[2*i+s] for s in (0,1)) for i,j in itertools.combinations(range(n),2))
eq=lambda A,B: np.array_equal(np.asarray(A,dtype=complex),np.asarray(B,dtype=complex))
print("1. conjugation in the occupation basis (exact)")
ok("2S^x, 2S^z real, 2S^y imaginary; same for the pseudospin",all(eq(np.conj(M[i][k]),(1,-1,1)[k]*M[i][k]) for M in (S2,E2) for i in range(n) for k in range(3)))
X=chi8(0,1,2); ok("scalar chirality is odd under conjugation and not zero",eq(np.conj(X),-X) and np.abs(X).max()>0)
ok("tau = 2(S+eta): Pauli relations on the whole site, even, commuting between sites, commuting with P_j",
   all(eq(tau[i][0]@tau[i][1],1j*tau[i][2]) and all(eq(tau[i][k]@tau[i][k],I) and eq(tau[i][k]@par,par@tau[i][k]) for k in range(3)) for i in range(n))
   and all(eq(tau[i][k]@tau[j][l],tau[j][l]@tau[i][k]) for i in range(n) for j in range(n) if i!=j for k in range(3) for l in range(3))
   and all(eq(tau[i][k]@P1[j],P1[j]@tau[i][k]) for i in range(n) for j in range(n) for k in range(3)))
ok("conjugation acts on tau as on Pauli matrices: iota intertwines",all(eq(np.conj(tau[i][k]),(1,-1,1)[k]*tau[i][k]) for i in range(n) for k in range(3)))
Uy=np.eye(4); Uy[np.ix_([1,2],[1,2])]=[[0,1],[-1,0]]            # one site in the order empty, down, up, double: exp(i pi S^y) up to the sign convention
ok("time reversal = rotation times conjugation has square +1,-1,-1,+1 on empty, one, one, two electrons",np.array_equal(np.diag(Uy@Uy),[1,-1,-1,1]))
fails("that square is one sign on the whole site, as type II of the magnet paper needs",len(set(np.diag(Uy@Uy)))==1)
print("2. second order, real hopping (exact integers)")
t=np.zeros((n,n),dtype=np.int64)
for i,j in itertools.combinations(range(n),2): t[i,j]=rng.integers(1,9)
T=hop(t); sub=lambda M: M[np.ix_(idx,idx)]
ex=sum(int(t[i,j])**2*(dot4(i,j)-I) for i,j in itertools.combinations(range(n),2))
ok("P T P = 0 and -P T^2 P = sum 4 t^2 (S.S - 1/4)",not sub(T).any() and eq(-sub(T@T),sub(ex)))
fails("the same with 2 t^2",eq(-2*sub(T@T),sub(ex)))
ok("third order vanishes for real hopping",not np.any(sub(T@T@T)))
print("3. third order, complex hopping (exact Gaussian integers)")
w=np.zeros((n,n),dtype=complex)
for i,j in itertools.combinations(range(n),2): w[i,j]=rng.integers(-5,6)+1j*rng.integers(-5,6)
Tw=hop(w); rhs=sum(-3*np.imag(w[i,j]*w[j,k]*np.conj(w[i,k]))*chi8(i,j,k) for i,j,k in itertools.combinations(range(n),3))
ok("P T^3 P = -24 sum Im(t_ij t_jk t_ki) S_i.(S_j x S_k) over the four triangles",eq(sub(Tw@Tw@Tw),sub(rhs)))
fails("the same with the other sign",eq(sub(Tw@Tw@Tw),-sub(rhs)))
ok("on singlets S1.(S2 x S4) = -S1.(S2 x S3), and S1.S3 = S2.S4",(lambda V:np.abs((chi8(0,1,3)+chi8(0,1,2))@V).max()<1e-12 and np.abs((dot4(0,2)-dot4(1,3))@V).max()<1e-12)(
   (lambda ev:ev[1][:,np.abs(ev[0])<1e-9])((lambda A:np.linalg.eigh(A+100*(I-P)))(sum(sum(S2[i][k] for i in range(n))@sum(S2[i][k] for i in range(n)) for k in range(3))))))
# sector: four electrons, S^z = 0
sz=sum(S2[i][2] for i in range(n)).real; sec=np.nonzero((np.diag(Nt)==4)&(np.diag(sz)==0))[0]; r=lambda M: M[np.ix_(sec,sec)]
bonds=list(itertools.combinations(range(n),2)); Hb={b:r(sum(cd[2*b[0]+s]@c[2*b[1]+s] for s in (0,1))).astype(float) for b in bonds}
Kin=0.5*sum(r((num[i]-I)@(num[i]-I)) for i in range(n)).astype(float)
Stot2=0.25*sum(r(sum(S2[i][k] for i in range(n))@sum(S2[i][k] for i in range(n))) for k in range(3)).real
Chi={q:r(chi8(*q))/8 for q in itertools.combinations(range(n),3)}
def H(t,U): return U*Kin+sum(t[b]*Hb[b]+np.conj(t[b])*Hb[b].T for b in bonds)
print("4. the sixteen low levels against the magnet (floating point)")
full4=np.nonzero(np.diag(Nt)==4)[0]; tt={b:0.5+0.1*rng.integers(1,8) for b in bonds}
Tf=hop(np.array([[tt.get((i,j),0) for j in range(n)] for i in range(n)]))[np.ix_(full4,full4)].astype(float)
Kf=0.5*sum((num[i]-I)@(num[i]-I) for i in range(n))[np.ix_(full4,full4)].astype(float)
m=np.linalg.eigvalsh(sub(sum(tt[b]**2*(dot4(*b)-I) for b in bonds))); err=[np.abs(U*np.linalg.eigvalsh(U*Kf+Tf)[:16]-m).max() for U in (40,80,160)]
ok("difference falls like 1/U^2",3.7<err[0]/err[1]<4.3 and 3.7<err[1]/err[2]<4.3,"errors %.4f %.4f %.4f"%tuple(err))
def low(t,U):                                                   # the two lowest singlets
    v=np.linalg.eigh(H(t,U)+1000*Stot2)[1][:,:2]; return v
def halves(V):                                                  # states of definite chirality in the pair
    x,u=np.linalg.eigh(V.conj().T@Chi[0,1,2]@V); return x,V@u
print("5. currents that flow in the ground states (floating point)")
def sq(al,be): return {(0,1):np.sqrt(1+al),(2,3):np.sqrt(1-al),(0,2):np.sqrt(1+be),(1,3):np.sqrt(1-be),(0,3):1.,(1,2):1.}
def current(t,U):
    x,v=halves(low(t,U)); J=1j*t[0,1]*(Hb[0,1]-Hb[0,1].T)
    f=-(24/U**2)*(t[0,1]*t[1,2]*t[0,2]*Chi[0,1,2]+t[0,1]*t[1,3]*t[0,3]*Chi[0,1,3])
    return x,[(v[:,s].conj()@J@v[:,s]).real for s in (0,1)],[(v[:,s].conj()@f@v[:,s]).real for s in (0,1)]
for U in (20,40,80):
    x,j,f=current(sq(0.2,0.5),U); print("   U=%d chirality %+.4f %+.4f current %+.3e %+.3e third order %+.3e"%(U,*x,*j,f[1]))
ok("opposite currents, leading order -(24/U^2) sum t t t <S1.(S2 x Sk)>",abs(j[0]+j[1])<1e-12 and abs(j[1]/f[1]-1)<0.02,"ratio at U=80: %.4f"%(j[1]/f[1]))
fails("a current for equal hoppings (the two triangles at the bond cancel)",abs(current(sq(0,0),80)[1][1])>1e-9)
V=low(sq(0.2,0.5),80); J=1j*sq(0.2,0.5)[0,1]*(Hb[0,1]-Hb[0,1].T); fails("a current in a real state of the pair",abs(V[:,0]@J@V[:,0])>1e-12)
print("6. a loop of real hoppings turns the two chiralities by opposite phases (floating point)")
def phases(path,U):
    V0=low(path[0],U); V=V0.astype(complex); gap=9e9
    for t in path[1:]:
        V1=low(t,U); O=V1.conj().T@V; u,s,vh=np.linalg.svd(O); V=V1@(u@vh)
        ev=np.linalg.eigvalsh(H(t,U)); pe=np.linalg.eigvalsh(V1.T@H(t,U)@V1); gap=min(gap,(ev[2]-pe[1])*U) if abs(pe[1]-ev[1])<1e-9 else -1
    W=V0.conj().T@V; x,h=halves(V0); h=V0.conj().T@h; M=h.conj().T@W@h
    return np.angle(np.diag(M)),abs(M[0,1])+abs(M[1,0]),gap
m=240; loop=lambda a0,b0,rad: [sq(a0+rad*np.cos(s),b0+rad*np.sin(s)) for s in np.linspace(0,2*np.pi,m+1)]
circ=loop(0.3,0.3,0.25)
th=[]
for U in (4,8,16,32):
    q,off,gap=phases(circ,U); th.append(q[1]); print("   U=%d phases %+.6f %+.6f  off-diagonal %.1e  U x gap above the pair %.4f"%(U,*q,off,gap))
q=phases(circ,4)[0]; ok("phases opposite, not zero",abs(q[0]+q[1])<1e-10 and abs(th[0])>1e-4)
q2=phases(circ[::2],4)[0]; ok("independent of the number of steps",abs(q2[1]/q[1]-1)<2e-3)
q3=phases(circ[::-1],4)[0]; ok("reversed by reversing the path",abs(q3[1]+q[1])<1e-9)
fails("a loop around the symmetric point gives a phase (the exchange (12)(34) reverses it and keeps the chirality)",abs(phases(loop(0,0,0.35),4)[0]).max()>1e-9); print("   ratios",["%.1f"%(th[i]/th[i+1]) for i in range(3)])
back=circ[:m//2+1]; back=back+back[::-1]; fails("a path there and back gives a phase",abs(phases(back,4)[0]).max()>1e-10)
fails("one hopping alone gives a phase",abs(phases([{**sq(0,0),(0,1):1+0.5*np.sin(s)} for s in np.linspace(0,2*np.pi,m+1)],4)[0]).max()>1e-10)
skew=loop(0.35,0.2,0.18); q=phases(skew,4)[0]; ok("opposite also on a loop without any symmetry",abs(q[0]+q[1])<1e-10 and abs(q[0])>1e-5,"%+.6f %+.6f"%tuple(q))
cx=[{**t,(0,3):t[0,3]*np.exp(0.7j)} for t in skew]; q=phases(cx,4)[0]; fails("phases opposite for complex hopping",abs(q[0]+q[1])<1e-6,"%+.6f %+.6f"%tuple(q))
print("7. number of sites in a cell of the exchange construction, one way to count (ESTIMATE)")
pm={'1':np.eye(2),'X':sig[0].real,'Y':sig[1],'Z':sig[2].real}
def pstr(M):                                                    # letters of a 4x4 Pauli string
    return [u+v for u in '1XYZ' for v in '1XYZ' if abs(np.trace(np.kron(pm[u],pm[v]).conj().T@M))>1e-9]
k=lambda u,v: np.kron(pm[u],pm[v]); G=[None,k('X','X'),k('X','Y'),k('X','Z'),k('Y','1'),k('Z','1')]
W={(0,0):G[1]@G[3],(1,0):G[2]@G[3],(1,1):G[2]@G[4],(0,1):G[1]@G[4]}
def prod(*ws):
    d={}
    for dx,dy in ws:
        for (x,y),M in W.items(): d[x+dx,y+dy]=d.get((x+dx,y+dy),np.eye(4))@M
    L=[pstr(M) for M in d.values()]; assert all(len(x)==1 for x in L); return ''.join(x[0] for x in L).replace('1','')
bond=lambda A,B: [(u+v).replace('1','') for u in pstr(A) for v in pstr(B)]
Ar=G[1]-1j*G[1]@G[5]; Al=G[2]+1j*G[2]@G[5]; Ad=1j*G[4]@G[5]
S=pstr(G[5])+bond(Ar,Al)+bond(G[3],Ad)+[prod((0,0)),prod((0,0),(1,0)),prod((0,0),(0,1))]+pstr(Ar)+pstr(G[3])+['YY','YY']
S=[s.replace('1','') for s in S]; S=[s+'Y' if s.count('Y')%2 else s for s in S]
ny=sum('Y' in s for s in S); L=[]
for s in S:
    if 'Y' in s:
        r2=s.count('Y'); q=len(s)-r2; L+=[r2+(q+1)//2+1,r2+q//2+1]
    else: L.append(len(s))
med=sum(2**(l+l%2-2) for l in L if l>2); qub=3+2*ny+2*med
print("   strings of the doubled model",S); print("   lengths after the removal of Y",sorted(L)); print("   qubits %d, electrons sites in a cell 4 x %d = %d"%(qub,qub,4*qub))
print("8. the common shift of a link (spins only, exact up to rounding)")
def spins(N): return [[np.kron(np.kron(np.eye(2**i),sig[k]/2),np.eye(2**(N-i-1))) for k in range(3)] for i in range(N)]
def second(N,groups,V):                                          # P, -P V K^-1 V P and P V K^-1 V K^-1 V P for K = sum over groups of (total spin)^2/2
    s=spins(N); K=sum(0.5*sum(sum(s[i][k] for i in g)@sum(s[i][k] for i in g) for k in range(3)) for g in groups); x,u=np.linalg.eigh(K)
    p=u[:,x<1e-9]; q=u[:,x>1e-9]; A=q.conj().T@V@p; w=A/x[x>1e-9][:,None]; return p.conj().T@V@p,-A.conj().T@w,w.conj().T@(q.conj().T@V@q)@w,V@p
def link(N,left,right,J): s=spins(N); return sum(J[a][b]*sum(s[i][k]@s[j][k] for k in range(3)) for a,i in enumerate(left) for b,j in enumerate(right))
def test(N,groups,left,right):
    J=rng.normal(size=(len(left),1 if len(right)==2 else len(right))); J=np.repeat(J,2,axis=1) if len(right)==2 else J   # a group and two free spins: J_k on both
    one=np.ones_like(J); part=one.copy(); part[0,:1 if len(right)==4 else 2]=0; A=second(N,groups,link(N,left,right,J)); B=second(N,groups,link(N,left,right,J+1.7*one)); C=second(N,groups,link(N,left,right,J+1.7*part))
    d=lambda a,b: np.abs(a-b).max(); return max(d(A[0],0*A[0]),np.abs(second(N,groups,link(N,left,right,one))[3]).max(),d(A[1],B[1])),d(A[1],C[1]),d(A[2],B[2])
for name,ar in (("two groups of four",(8,[range(4),range(4,8)],range(4),range(4,8))),("a group of four and two free spins",(6,[range(4)],range(4),range(4,6)))):
    good,ctl,third=test(*ar); ok("equal shift of all pairs of the link kills singlets and leaves order two unchanged: "+name,good<1e-12,"%.0e"%good)
    fails("a shift of some pairs only: "+name,ctl<1e-9); print("   order three does change, by %.2f: it belongs to the remainder of higher order"%third)
mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20; print("peak %.0f MB"%mb); ok("memory below 280 MB",mb<280)
print("RESULT:","all passed" if not bad else "FAILED "+"; ".join(bad)); sys.exit(bool(bad))
