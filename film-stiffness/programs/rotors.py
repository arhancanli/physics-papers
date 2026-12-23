"""Quantum rotors on few sites by exact diagonalisation: Lemma 3.1, Lemma 2.1(a), the formula in the proof of Corollary 2.4,
inequality (2.8) with the factor J/2."""
import numpy as np, itertools, math, sys
bad=0; count=0; quiet=False
def chk(name,l,r,tol=1e-6):
    global bad,count
    count+=1
    if not l<=r+tol*(1+abs(r)):
        bad+=1
        if not quiet: print("VIOLATION",name,l,r)
def torus(a,b,U,J,beta,phis,N,J2=0.0):
    n=a*b; S=np.array(list(itertools.product(range(-N,N+1),repeat=n))); tot=S.sum(1); out=np.zeros(len(phis))
    ix=lambda x,y:(x%a)*b+y%b
    B=[(ix(x,y),ix(x+1,y),(x+1)//a,J) for x in range(a) for y in range(b)]+[(ix(x,y),ix(x,y+1),0,J) for x in range(a) for y in range(b)]
    if J2: B+=[(ix(x,y),ix(x+2,y),(x+2)//a,J2) for x in range(a) for y in range(b)]
    for q in range(N*n+1):
        s=S[tot==q]; key={tuple(v):i for i,v in enumerate(s)}; hop=[]
        for i,j,w,c in B:
            H=None
            if i!=j:
                H=np.zeros((len(s),len(s)))
                for k,v in enumerate(s):
                    t=v.copy(); t[i]+=1; t[j]-=1; m=key.get(tuple(t))
                    if m is not None: H[m,k]=1
            hop.append((H,w,c))
        for f,ph in enumerate(phis):
            M=np.diag(U/2*(s**2).sum(1)).astype(complex)
            for H,w,c in hop:
                M-=c*math.cos(w*ph)*np.eye(len(s)) if H is None else c/2*(H*np.exp(1j*w*ph)+H.T*np.exp(-1j*w*ph))
            out[f]+=(1 if q==0 else 2)*np.exp(-beta*np.linalg.eigvalsh(M)).sum()
    return out
G=16; ph=np.arange(G)*2*math.pi/G
odd=lambda p:p[1::2].sum()
non=lambda p:1-p[0]
def tori(U,J,beta,N,J2=0.0):
    D={}
    for s in ((1,1),(2,1),(1,2),(2,2),(4,1),(1,4)):
        z=torus(*s,U,J,beta,ph,N,J2); R=z/z[0]; D[s]=(z[0],R,np.fft.fft(R).real/G)
    for a,b in ((1,1),(1,2),(2,1)):
        Z,R,p=D[(a,b)]; Z2,_,p2=D[(2*a,b)]; k=Z2/Z**2; chk("(a)",R[8],k)
        for f in (odd,non): chk("(b)",f(p2),f(p)**2/(2*k))
        Z3,_,p3=D[(a,2*b)]; k=Z3/Z**2
        for f in (odd,non): chk("(c)",f(p3),(1-(1-f(p))**2)/k)
    for Z,R,p in D.values():
        for i in range(G):
            for j in range(G): chk("Lemma 2.1(a)",(R[i]*R[j])**2,R[(i+j)%G]*R[(i-j)%G])
    return odd(D[(2,1)][2]),odd(D[(2,2)][2]),odd(D[(4,1)][2])
def corr(n,bonds,U,J,beta,N,ts):
    """<e^{i th_a(0)} e^{-i th_b(t)}> for all a,b and t in ts"""
    S=np.array(list(itertools.product(range(-N,N+1),repeat=n))); dim=len(S); w=(2*N+1)**np.arange(n-1,-1,-1); H=np.diag(U/2*(S**2).sum(1)).astype(float)
    up=[]
    for a in range(n):
        A=np.zeros((dim,dim)); i=np.where(S[:,a]<N)[0]; A[i+w[a],i]=1; up.append(A)
    for a,b in bonds: X=up[a]@up[b].T; H-=J/2*(X+X.T)
    e,V=np.linalg.eigh(H); e-=e[0]; Z=np.exp(-beta*e).sum(); O=[V.T@A@V for A in up]
    return np.array([[[np.sum(O[a]*O[b]*np.exp(-(beta-t)*e)[:,None]*np.exp(-t*e)[None,:])/Z for t in ts] for b in range(n)] for a in range(n)])
def half_constant():
    x,wt=np.polynomial.legendre.leggauss(8); big=0
    for U,J,beta,N in ((2,1,1,2),(4,2,1,2),(8,2,2,2),(1,.4,2,3)):
        ts=(x+1)*beta/2; w=wt*beta/2; ring=[(0,1),(1,2),(2,3),(3,0)]
        if N==3: ring=[(0,1),(1,2)]
        n=4 if N==2 else 3; y=2; full=corr(n,ring,U,J,beta,N,[0.0]+list(ts))
        for B in ([0],[0,1]) if n==4 else ([0],[0,1]):
            inner=[b for b in ring if b[0] in B and b[1] in B]; GB=corr(len(B),inner,U,J,beta,N,list(ts)); rhs=0
            for a,b in ring:
                if (a in B)!=(b in B):
                    p,q=(a,b) if a in B else (b,a); rhs+=J/2*(w*GB[0][p]*full[q][y][1:]).sum()
            l=full[0][y][0]; big=max(big,l/rhs); chk("(2.8) U=%g J=%g"%(U,J),l,rhs); print("  U=%g J=%g beta=%g B=%s: G=%.5f <= %.5f"%(U,J,beta,B,l,rhs))
    return big
if len(sys.argv)>1 and sys.argv[1]=="control":
    quiet=True; tori(1,2,1,3,J2=-1.5); print("frustrated second-neighbour coupling: violations",bad); print("RESULT","OK" if bad==0 else "FAIL"); sys.exit(bad>0)
for U,J,beta in ((1,1,1),(1,2,1),(2,2,1),(.7,1,1.5),(1,4,1),(4,4,1)):
    a=tori(U,J,beta,3); b=tori(U,J,beta,2) if U>=2 else None
    print("U=%g J=%g beta=%g: P(odd) on (2,1),(2,2),(4,1): %.4f %.4f %.4f"%((U,J,beta)+a)+("" if b is None else "   cut-off 2: %.4f %.4f %.4f"%b))
print("tori: checks",count,"violations",bad)
print("inequality (2.8):"); print("  largest ratio %.4f"%half_constant())
n=np.arange(-60,61)
for bu in (.01,.3,1,3,10,60):
    a=np.exp(-bu*n*n/2); m=np.arange(0,60); I=4*((np.exp(-bu*m*m/2)-np.exp(-bu*(m+1)**2/2))/(2*m+1)).sum()/a.sum()/bu
    t=np.linspace(0,1,2001); d=np.array([np.sum(np.exp(-bu*((1-s)*n*n+s*(n+1)**2)/2)) for s in t])/a.sum()
    chk("one site",abs(((d[1:]+d[:-1])/2).mean()-I),2e-5); chk("one site <= 1",I,1); chk("one site <= 4/(beta U)",I,4/bu)
print("checks",count,"violations",bad); print("RESULT","OK" if bad==0 else "FAIL"); sys.exit(bad>0)
