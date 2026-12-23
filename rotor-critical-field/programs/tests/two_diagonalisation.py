# own exact diagonalisation against (2.3), against the operator inequality of Section 4 with non-normal K, and against Gaussian domination with a complex h. T=0. J=1.
import numpy as np, scipy.sparse as sp, scipy.linalg as la, sys, resource, time, itertools
from scipy.sparse.linalg import eigsh
from scipy.optimize import minimize
from math import pi,sqrt
rng=np.random.default_rng(7)
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>560: print("STOP memory",m); sys.exit()
    return m
def lattice(kind):
    if kind=='ring4': return 4,[(i,(i+1)%4) for i in range(4)]
    if kind=='2x2': return 4,[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)]      # torus L=2, double bonds
    if kind=='4x2':
        s=lambda i,j:(i%4)*2+j%2
        return 8,[(s(i,j),s(i+1,j)) for i in range(4) for j in range(2)]+[(s(i,j),s(i,j+1)) for i in range(4) for j in range(2)]
class Arr:
    def __init__(s,kind,cut,Ns=(0,),off=0.):
        s.V,s.b=lattice(kind); s.cut=cut; s.sec=[]
        for N in Ns:
            c=np.array([()],dtype=np.int16).reshape(1,0)
            for i in range(s.V):
                r=np.arange(-cut,cut+1); c=np.concatenate([np.column_stack([c,np.full(len(c),x,dtype=np.int16)]) for x in r])
                left=(s.V-1-i)*cut; t=c.sum(1); c=c[abs(N-t)<=left]
            key=np.zeros(len(c),dtype=np.int64)
            for i in range(s.V): key=key*(2*cut+1)+(c[:,i]+cut)
            o=np.argsort(key); c=c[o]; key=key[o]; hop={}
            pw=np.array([(2*cut+1)**(s.V-1-i) for i in range(s.V)],dtype=np.int64)
            for x in range(s.V):
                for y in range(s.V):
                    if x==y: continue
                    # conj(u_x)u_y: n_x-1, n_y+1
                    ok=np.nonzero((c[:,x]>-cut)&(c[:,y]<cut))[0]; tgt=np.searchsorted(key,key[ok]-pw[x]+pw[y]); hop[x,y]=(tgt,ok)
            s.sec.append((((c-off).astype(float)**2).sum(1),hop,len(c)))
    def e0(s,U,K,const,sec=None):    # lowest eigenvalue of (U/2)sum n^2 + sum_xy K_xy conj(u_x)u_y + const, K Hermitian
        best=9e9
        for i,(n2,hop,dim) in enumerate(s.sec):
            R=[];C=[];X=[]
            for (x,y),(t,o) in hop.items():
                if abs(K[x,y])>1e-14: R.append(t);C.append(o);X.append(np.full(len(o),K[x,y]))
            H=sp.csr_matrix((np.concatenate(X),(np.concatenate(R),np.concatenate(C))),shape=(dim,dim))+sp.diags(U/2*n2+np.trace(K).real).astype(complex)
            e=eigsh(H,k=1,which='SA',tol=1e-10,ncv=30,return_eigenvectors=False)[0]; best=min(best,e+const)
        guard(); return best
def Dmat(a,A):
    D=np.zeros((a.V,a.V),complex)
    for (x,y),t in zip(a.b,A): D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*t);D[y,x]-=np.exp(-1j*t)
    return D       # <v,Dv>=sum|v_x-e^{iA}v_y|^2
def sq(M): w,v=la.eigh(M); return (v*np.sqrt(np.maximum(w,0)))@v.conj().T
def maxW(D,U):
    # concave maximisation of (1/2)sum W - sqrt(U/2) Tr[sqrt D - sqrt(D-W)], 0<=W<=D
    V=len(D); l=la.eigvalsh(D); tr=np.sqrt(np.maximum(l,0)).sum(); c=sqrt(U/2)
    def f(W):
        w,v=la.eigh(D-np.diag(W))
        if w[0]<=1e-13: return 1e6,np.zeros(V)
        q=np.sqrt(w); return -(W.sum()/2-c*(tr-q.sum())), -(.5-.5*c*((abs(v)**2)/q).sum(1))
    W=np.full(V,.5*l[0]); val,g=f(W); step=.1
    for it in range(4000):
        d=-g; Wn=np.maximum(W+step*d,0); vn,gn=f(Wn)
        if vn<val-1e-15: W,val,g=Wn,vn,gn; step*=1.6
        else: step*=.5
        if step<1e-13: break
    w=la.eigvalsh(D-np.diag(W)); cost=c*(tr-np.sqrt(np.maximum(w,0)).sum()); return -val,W,cost,l[0]
print("== (2.3), best W for each A, search over A. worst = min of [E(A)-E(0)-RHS]; ratio = needed cost/allowed cost over W on a scale grid")
for kind,cut,Us,nA in (('ring4',11,(.05,.3,1.,2.,4.),40),('2x2',11,(.05,.3,1.,4.,9.,20.),40),('4x2',2,(6.,12.),6)):
    a=Arr(kind,cut); a2=Arr(kind,cut-1); nb=len(a.b)
    for U in Us:
        z=np.zeros(nb); E0=a.e0(U,Dmat(a,z)/2,-nb*1.); E0b=a2.e0(U,Dmat(a,z)/2,-nb*1.)
        def test(A,full=False):
            D=Dmat(a,A); dE=a.e0(U,D/2,-nb*1.)-E0; val,W,cost,l1=maxW(D,U); marg=dE-val; rat=-9; r2=9
            if l1>1e-9:
                for s in (.3,.7,.95,1.):          # W scaled towards the edge: W=s*Wedge, Wedge from the direction of W (or uniform)
                    for dirn in (np.ones(a.V),W+1e-6):
                        h=sq(la.inv(D)); m=la.eigvalsh(h@np.diag(dirn)@h)[-1]; We=s*dirn/m; Z=la.eigvalsh(D-np.diag(We))
                        cs=sqrt(U/2)*(np.sqrt(la.eigvalsh(D)).sum()-np.sqrt(np.maximum(Z,0)).sum()); rat=max(rat,(We.sum()/2-dE)/cs); r2=min(r2,dE/(We.sum()/2))
            return marg,rat,dE,val,r2
        wm=9;wr=-9;wA=None;bestpos=0
        for i in range(nA):
            A=rng.uniform(-pi,pi,nb)*rng.choice([.1,.4,1]); t=test(A)
            if t[0]<wm: wm=t[0]
            if t[1]>wr: wr=t[1];wA=A
            if t[2]>0: bestpos=max(bestpos,t[3]/t[2])
        if kind!='4x2':
            s=minimize(lambda A:-test(A)[1],wA,method='Nelder-Mead',options=dict(maxfev=120)); wr=max(wr,-s.fun); wm=min(wm,test(s.x)[0])
        print(kind,"cut",cut,"U/J",U,"trunc err E0 %.1e"%abs(E0-E0b),"min margin %.3e"%wm,"max needed/allowed %.4f"%wr,"best RHS/dE %.4f"%bestpos,flush=True)
print("== controls on ring4 (must be violated: negative margin)")
a=Arr('ring4',11); U=.05; A=np.full(4,pi/4); D=Dmat(a,A); E0=a.e0(U,Dmat(a,0*A)/2,-4.); dE=a.e0(U,D/2,-4.)-E0; val,W,cost,l1=maxW(D,U)
print("flux pi: dE %.5f RHS %.5f"%(dE,val)," control J/2 -> 1.15 J/2: margin %.5f"%(dE-val-.075*W.sum())," control cost/5: margin %.5f"%(dE-val-.8*cost))
U=6.; E0=a.e0(U,Dmat(a,0*A)/2,-4.); dE=a.e0(U,D/2,-4.)-E0; print("U/J 6, W=l_1 without the cost: margin %.4f"%(dE-2*la.eigvalsh(D)[0]))
print("== operator inequality of Section 4 with random non-normal T, best S, and random S; sectors N=-2..2")
for kind,cut in (('ring4',8),('2x2',8)):
    a=Arr(kind,cut,Ns=(-2,-1,0,1,2)); nb=len(a.b); V=a.V
    for U in (.3,1.,4.):
        E0=a.e0(U,Dmat(a,np.zeros(nb))/2,-nb*1.); mn=9; mn2=9; nn=0; sharp=9; ctl=9
        for i in range(14):
            A=rng.uniform(-pi,pi,nb)*rng.choice([0,.3,1]); D=Dmat(a,A); T=(rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)))*rng.choice([.05,.2,.5])+np.eye(V)*rng.choice([0,.3,1]); nn=max(nn,la.norm(T@T.conj().T-T.conj().T@T))
            Q=D-(np.eye(V)-T).conj().T@D@(np.eye(V)-T); Q=(Q+Q.conj().T)/2
            lo=a.e0(U,D/2-Q/2,-nb*1.)-E0; costopt=sqrt(U/2)*la.svdvals(sq(D)@T).sum()
            G=rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)); S=sqrt(U/8)*(np.eye(V)+.3*G@G.conj().T/V); cS=.5*np.trace(D@S).real+U/4*np.trace(la.solve(S,T@T.conj().T)).real
            mn=min(mn,(lo+costopt)/costopt); mn2=min(mn2,(lo+cS)/cS); assert cS>=costopt-1e-9
        print(kind,"U/J",U,"min (lowest eigenvalue + cost)/cost: best S %.4f random S %.4f"%(mn,mn2)," non-normality of T up to %.2f"%nn,flush=True)
print("== Gaussian domination with complex h, no charge conservation, ring4, cut 4")
c=4; n=np.arange(-c,c+1); I=sp.identity(9); up=sp.diags(np.ones(8),-1); op=lambda M,i: sp.kron(sp.kron(sp.identity(9**i),M),sp.identity(9**(3-i)),format='csr')
u=[op(up,i) for i in range(4)]; N2=sum(op(sp.diags(n.astype(float)**2),i) for i in range(4))
for off in (0,):
  for U in (1.,3.):
    def E(A,h):
        H=(U/2)*N2.astype(complex)
        for i in range(4):
            j=(i+1)%4; H=H-.5*(np.exp(1j*A[i])*u[i].getH()@u[j]+np.exp(-1j*A[i])*u[j].getH()@u[i])
            X=np.conj(h[i])*(u[i]-np.exp(1j*A[i])*u[j]); H=H-.5*(X+X.getH())+.5*abs(h[i])**2*sp.identity(9**4)
        return eigsh(H.tocsr(),k=1,which='SA',tol=1e-9,return_eigenvectors=False)[0]
    e0=E(np.zeros(4),np.zeros(4)); m=9
    for i in range(25): m=min(m,E(rng.uniform(-pi,pi,4)*rng.choice([0,.3,1]),(rng.normal(size=4)+1j*rng.normal(size=4))*rng.choice([.1,.4,1]))-e0)
    print("U/J",U,"min E(A,h)-E(0,0) %.5f"%m,flush=True)
print("RESULT ed maxrss MB",guard())
