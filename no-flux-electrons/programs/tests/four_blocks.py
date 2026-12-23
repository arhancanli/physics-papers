# Fourth set: own diagonalisation of the blocks (all particle numbers), J_0 and Dl from the second-order energy of two blocks, slot length and growth.
import numpy as np, math, resource
def fock(n):
    m=2*n; D=1<<m; ops=[]
    idx=np.arange(D)
    for j in range(m):
        occ=(idx>>j)&1; sg=np.ones(D)
        for i in range(j): sg*=1-2*((idx>>i)&1)
        A=np.zeros((D,D),dtype=np.float32); s=idx[occ==1]; A[s^(1<<j),s]=sg[s]; ops.append(A)
    return ops
def run(name,T,U,v,cache={}):
    n=len(v); 
    if n not in cache: cache.clear(); cache[n]=fock(n)
    c=cache[n]; D=1<<(2*n); idx=np.arange(D)
    occ=[(idx>>j)&1 for j in range(2*n)]
    K=np.zeros((D,D))
    for s in (0,1):
        for x in range(n):
            for y in range(n):
                if T[x][y]: K-=T[x][y]*(c[2*x+s].T@c[2*y+s])
    K[idx,idx]+=U*sum((occ[2*x]-.5)*(occ[2*x+1]-.5) for x in range(n))
    N=sum(occ); Nu=sum(occ[0::2])
    E=np.zeros(D); W=np.zeros((D,D)); lab=np.zeros(D,int); pos=0
    for a in range(n+1):
        for b in range(n+1):
            I=idx[(Nu==a)&(N-Nu==b)]; e,w=np.linalg.eigh(K[np.ix_(I,I)]); k=len(I)
            E[pos:pos+k]=e; W[np.ix_(I,range(pos,pos+k))]=w; lab[pos:pos+k]=a+b; pos+=k
    e0=E.min(); E-=e0
    low=[E[lab==m].min() for m in range(2*n+1)]
    ker=np.where(E<1e-9)[0]; gap=np.sort(E)[len(ker)]
    fm=[i for i in ker if lab[i]==n-1]; fp=[i for i in ker if lab[i]==n+1]
    ok=len(ker)==2 and len(fm)==1 and len(fp)==1
    print("%s: lowest level minus E0 for N=0.. : %s"%(name," ".join("%.4f"%z for z in low)))
    if not ok: print("  kernel has dimension",len(ker)); return
    odd_gap=min(low[m] for m in range(2*n+1) if m%2)
    a=[W.T@(sum(v[x]*c[2*x+s] for x in range(n)).astype(float)@W) for s in (0,1)]
    f=[fm[0],fp[0]]
    # T f_i f_j = sum_s a*f_i (x) a f_j - a f_i (x) a* f_j
    den=E[:,None]+E[None,:]; h=np.zeros((4,4)); V=[]
    for i in f:
        for j in f:
            V.append(sum(np.outer(a[s].T[:,i],a[s][:,j])-np.outer(a[s][:,i],a[s].T[:,j]) for s in (0,1)))
    bad=max(abs(z[den<1e-9]).max() for z in V)
    den[den<1e-9]=1
    for p in range(4):
        for r in range(4): h[p,r]=-(V[p]*V[r]/den).sum()
    # order mm,mp,pm,pp ; h=-(J0/2)(S+S-+h.c.)+J0 Dl S3S3+c0
    J0=-2*h[1,2]; Dl=(h[0,0]+h[3,3]-h[1,1]-h[2,2])/J0
    lin=max(abs(h[3,3]-h[0,0]),abs(h[1,1]-h[2,2])); other=max(abs(h[0,1:]).max(),abs(h[3,:3]).max(),bad)
    print("  J0=%.6f (J0*|U|=%.4f) Dl=%.8f 1-Dl=%.5f ; terms linear in S3 %.1e, other entries %.1e ; gap %.6f, lowest odd level %.6f, pair binding 2E5-E4-E6 = %.6f"%(J0,J0*abs(U),Dl,1-Dl,lin,other,gap,odd_gap,2*low[n]))
    # slot: eta_l and growth of a(t)
    cm=a[0][f[0],:]*a[1][:,f[1]]; I=np.where(abs(cm)>1e-10)[0]; e=E[I]; C=np.outer(cm[I],cm[I]); S=e[:,None]+e[None,:]
    print("  J0 from int rho^2: %.6f"%(4*(C/S).sum()))
    eta=lambda l:(C*(1-np.exp(-S*l))/S**2).sum()/(l*(C/S).sum())
    M=abs(a[0])>1e-8; w=(E[:,None]-E[None,:])[M].max()
    global RHO; RHO=lambda s:(cm[I]*np.exp(-e*s)).sum()
    return J0,Dl,gap,eta,w,a,E
def slot(name,r,etamax,al=None):
    J0,Dl,gap,eta,w,aa,E=r; a=aa[0]; pr=aa[0]@aa[1]
    lo,hi=.1,1e6
    for _ in range(80):
        m=math.sqrt(lo*hi); (lo,hi)=(m,hi) if eta(m)>etamax else (lo,m)
    l=hi
    M=abs(a)>1e-8; dE=(E[:,None]-E[None,:]); lg=lambda t:(np.log(abs(a[M]))+t*dE[M]).max()   # log of the largest entry of a(t): lower bound of its norm
    print("  %s: eta_l <= %.3f needs l >= %.1f ; |a(l/2)| >= e^{%.1f} = 10^{%.1f}"%(name,etamax,l,lg(l/2),lg(l/2)/math.log(10)))
    M=abs(pr)>1e-8; two=(np.log(abs(pr[M]))+l/2*dE[M]).max(); print('  %s: |a_up(l/2) a_dn(l/2)| >= 10^{%.1f}'%(name,two/math.log(10)))
    if al is None: return
    # block part of the norm sum m of [PS], per lambda: 2 types, 2 spin orders, int int |rho| |a(t)a(t')|; condition 4*6*e^4*m<=1/16
    n=24; t=(np.arange(n)+.5)*l/n-l/2; at=[[np.exp(x*E)[:,None]*z*np.exp(-x*E)[None,:] for x in t] for z in aa]; nm=lambda X:np.linalg.norm(X,2)
    m=2*sum(abs(al(t[i]-t[j]))*(nm(at[0][i]@at[1][j])+nm(at[1][i]@at[0][j]))*(l/n)**2*(.5 if i==j else 1) for i in range(n) for j in range(i+1))
    print("  %s: norm sum m >= %.3g lambda ; 4*6*e^4*m <= 1/16 gives lambda <= %.2g (energy unit of the block)"%(name,m,1/(384*math.exp(4)*m)))
def tri(t): return [[0,t,-t],[t,0,0],[-t,0,0]]
def pent(t):
    return [[0 if i==j else (t if (i-j)%5 in(1,4) else -t) for j in range(5)] for i in range(5)]
def main5(tp):
    T=np.zeros((5,5)); 
    for x,y,z in((0,1,1),(0,3,1),(1,3,tp),(0,2,-1),(0,4,-1),(2,4,-tp)): T[x,y]=T[y,x]=z
    return T
print("three orbitals, attraction -U (U=1)")
for ut in (2,4,8,20,60):
    r=run(" U/t=%g"%ut,tri(1/ut),-1.0,(2,1,1))
for ut in (20,60):
    r=run(" U/t=%g"%ut,tri(1/ut),-1.0,(2,1,1)); slot("U/t=%g, U=1"%ut,r,.26,RHO)
print("five orbitals, attraction (U=1)")
for ut in (20,): run(" U/t=%g"%ut,pent(1/ut),-1.0,(1,)*5)
print("block of the pair-stiffness paper, repulsion +6/5, t'=0.365")
r=run(" main",main5(.365),1.2,(1,.5,.5,.5,.5)); slot("main",r,.097)
print("controls: the same block, other U or contact")
for U in (.6,2.4): run(" U=%g"%U,main5(.365),U,(1,.5,.5,.5,.5))
run(" contact corner only",main5(.365),1.2,(1,0,0,0,0))
print("RESULT ok MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
