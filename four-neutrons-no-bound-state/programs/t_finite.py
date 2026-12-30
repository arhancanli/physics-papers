# Test of the reduction in finite models: 3 and 4 fermions with spin on five momenta (mod 5) and one or two random pair functions. The spectrum of T^-1/2 (sum U) T^-1/2 on antisymmetric states, built from the
# definition, must be the one of 1-Q (Lemma 2).  Then the inequality of Lemma 3 on a grid in one dimension.  Controls: wrong signs of the exchange terms give other numbers.
import numpy as np, itertools; from math import sqrt, factorial; rng=np.random.default_rng(7); L=5; h=3 # 3 = 1/2 mod 5
modes=[(p,s) for p in range(L) for s in (0,1)]; eps=np.array([.3,.8,1.7,1.7,.8])  # any positive one-body energy
def pairfun(): # random complex g(k;s1,s2) = -g(-k;s2,s1)
    g=rng.normal(size=(L,2,2))+1j*rng.normal(size=(L,2,2)); return g-np.array([[[g[-k%L,b,a] for b in (0,1)] for a in (0,1)] for k in range(L)])
def sgn(p): return np.linalg.det(np.eye(len(p))[list(p)])
def model(N,G,sx=1.,sd=1.):
    S=[s for s in itertools.product(range(2*L),repeat=N) if sum(modes[i][0] for i in s)%L==0]; ix={s:i for i,s in enumerate(S)}; n=len(S); T=np.array([sum(eps[modes[i][0]] for i in s) for s in S])
    perm=lambda p:np.array([ix[tuple(s[j] for j in p)] for s in S]) # (P f)(1..N)=f(p(1)..p(N))
    M=[c for c in itertools.combinations(range(2*L),N) if sum(modes[i][0] for i in c)%L==0]; B=np.zeros((n,len(M))) # orthonormal basis of the antisymmetric states
    for j,c in enumerate(M):
        for p in itertools.permutations(range(N)): B[ix[tuple(c[k] for k in p)],j]=round(sgn(p))/sqrt(factorial(N))
    rest=sorted({s[2:] for s in S}); ir={r:i for i,r in enumerate(rest)}; As=np.zeros((n,len(G)*len(rest)),complex) # A*: chi -> f
    for i,s in enumerate(S):
        (p1,s1),(p2,s2)=modes[s[0]],modes[s[1]]
        for m,g in enumerate(G): As[i,m*len(rest)+ir[s[2:]]]=g[(p1-p2)*h%L,s1,s2]
    Ti=1/np.sqrt(T); X=Ti[:,None]*B; H=0 # sum over all pairs from the definition: U_ij is U_12 with the arguments reordered
    for i,j in itertools.combinations(range(N),2):
        q=perm([i,j]+[k for k in range(N) if k not in (i,j)]); Z=np.empty_like(X); Z[q]=X; Y=As.conj().T@Z; H=H+Y.conj().T@Y
    ev=np.linalg.eigvalsh((H+H.conj().T)/2)
    if N==4: # chi antisymmetric under 3<->4
        sw=np.array([ir[(r[1],r[0])] for r in rest]); C=np.eye(len(rest))-np.eye(len(rest))[sw]; w,V=np.linalg.eigh(C); C=V[:,w>1]; C=np.kron(np.eye(len(G)),C)
    else: C=np.eye(len(G)*len(rest))
    f=As@C; D=np.eye(C.shape[1])-f.conj().T@(f/T[:,None]); ex=lambda p:f.conj().T@(f[perm(p)]/T[:,None])
    Q=D-sd*ex((2,3,0,1))+4*sx*ex((0,2,1,3)) if N==4 else D+2*sx*ex((0,2,1)); e2=np.linalg.eigvalsh(np.eye(len(Q))-(Q+Q.conj().T)/2); return ev,e2,Q
W=[]
for N in (3,4):
    for ng in (1,2):
        G=[pairfun()*.35 for _ in range(ng)]; ev,e2,Q=model(N,G); k=min((ev>1e-9).sum(),(e2>1e-9).sum()); W.append(abs(np.sort(ev)[::-1][:k]-np.sort(e2)[::-1][:k]).max()); print('N',N,'functions',ng,'largest eigenvalue of T^-1/2 sum U T^-1/2 on antisymmetric states %.12f, of 1-Q %.12f'%(ev[-1],e2[-1]),'all nonzero eigenvalues equal: %.1e'%abs(np.sort(ev)[::-1][:k]-np.sort(e2)[::-1][:k]).max(),k)
        lam=1/ev[-1]
        for fac in (.99,1.01): g2=[g*np.sqrt(lam*fac) for g in G]; ev,e2,Q=model(N,g2); print('   coupling %.2f of critical: lowest of (T-sum U)/T %.4f, lowest eigenvalue of Q %.4f'%(fac,1-ev[-1],1-e2[-1]))
        print('   controls: sign of the exchange term changed %.4f'%model(N,g2,sx=-1)[1][-1],'sign of the double exchange changed %.4f'%model(N,g2,sd=-1)[1][-1] if N==4 else '','(right 1.0100)')
# Lemma 3 on a grid (one dimension, odd g, chi(P;u) odd in u): |Xc|<=<chi,(u^2/kappa^2)(D(kappa)-D(0))chi>, and equality T=u^2+v^2+P^2/2
x=np.linspace(-3,3,41); x=x+0.; dx=x[1]-x[0]; g=np.array([x*np.exp(-x*x),x**3*np.exp(-.7*x*x)*.6]); r=[]; v=x; ok=np.abs(v)>1e-12
for _ in range(200):
    P=rng.uniform(0,2); c=[(lambda z:z-z[::-1])(rng.normal(size=(2,41))+1j*rng.normal(size=(2,41))) for _ in (0,1)] # chi(P;.) and chi(-P;.)
    if _%4==0: # adversary: chi concentrated where the bound could be sharp
        s=rng.uniform(.1,1.5); c=[np.array([g[m]*np.exp(-x*x*s)*rng.normal() for m in (0,1)]) for _ in (0,1)]; c[1]=c[0]
    T=x[:,None]**2+v[None,:]**2+P*P/2; a1,b1=c; Xc=0; rhs=0
    for cp,cm in ((a1,b1),(b1,a1)): # P and -P
        a=np.einsum('nv,nu->uv',g,cp); b=np.einsum('mu,mv->uv',g,cm); Xc+=(np.conj(a)*b/T).sum()*dx*dx
        kap=x*x+P*P/2; D=np.array([[[(g[n]*g[m]*(ok/np.where(ok,v*v,1)-1/(v*v+t))*ok).sum()*dx if t>0 else 0 for t in kap] for m in (0,1)] for n in (0,1)]); rhs+=np.einsum('nu,nmu,mu->',np.conj(cp),D*(x*x/np.where(kap>0,kap,1)),cm*0+cp).real*dx
    r.append(abs(Xc)/rhs)
print('RESULT finite model: largest difference of eigenvalues %.1e, largest ratio in Lemma 3 %.3f'%(max(W),max(r)),'OK' if max(W)<1e-10 and max(r)<1 else 'FAIL'); print('Lemma 3, one dimension: largest |Xc|/bound in 200 trials %.4f'%max(r))
