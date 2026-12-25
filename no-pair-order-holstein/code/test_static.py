# Tests of Section 11 (Theorem B) in ordinary floating point; they could have refuted single steps, they are NOT proofs. kappa = 1.
import numpy as np, math
A=lambda M:np.abs(np.linalg.eigvalsh(M)).sum(); H=lambda x,e,T:np.sqrt((x-e)**2+T)-e
# 1 lemma on one level: G(+-r) >= H(r,e_+-) on random hermitian matrices
rng=np.random.default_rng(21); w=9.; c=0; yq=0
for tr in range(20000):
    n=int(rng.integers(1,6)); R=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))*(tr%2); R=(R+R.conj().T)*rng.choice([.05,.3,1,3]); t=rng.normal(size=n)+1j*rng.normal(size=n)*(tr%2)
    tau=rng.uniform(.1,1); t*=tau/np.linalg.norm(t); T=4*tau*tau
    def G(x): M=np.zeros((n+1,n+1),complex); M[0,0]=x; M[0,1:]=t.conj(); M[1:,0]=t; M[1:,1:]=R; return A(M)-A(R)
    al=rng.uniform(-1.5,1.5); r=abs(al)+rng.exponential(1); g0=G(al); y=g0+al; q=g0-al; yq+=y*q>T+1e-9
    if y>1e-8: w=min(w,G(r)-H(r,.5*(T/y-q),T)); c+=1
    if q>1e-8: w=min(w,G(-r)-H(r,.5*(T/q-y),T)); c+=1
ok1=w>-1e-8 and yq==0; print("1 one level: smallest left minus right %.1e in %d cases, violations of (G+a)(G-a) <= 4 tau^2: %d"%(w,c,yq))
def torus(*L):
    N=int(np.prod(L)); t=np.zeros((N,N)); d=len(L)
    for i in range(N):
        x=list(np.unravel_index(i,L))
        for k in range(d): z=x[:]; z[k]=(z[k]+1)%L[k]; j=np.ravel_multi_index(z,L); t[i,j]+=1/(2*d); t[j,i]+=1/(2*d)
    return t
# 2 partial coupling: two bad sites at distance r, coupled with a random factor s: Tr|M| - 2Tr|h| minus the sum of the single energies
t=torus(14,4); N=len(t); out=[]
for r in (1,2,3,4,6):
    m=0
    for tr in range(60):
        g=1.05 if tr%2 else 1.3; rho=rng.choice([1,-1],N)*rng.uniform(g,1.6,N) if tr%3 else np.full(N,g)*rng.choice([1,-1]); B=[1,4*r+1]
        sg=rng.uniform(-g,g,2) if tr%4<2 else rng.choice([1,-1],2)*g*rng.uniform(.9,1.6,2); h=np.diag(rho)-t; s=rng.random(); E=np.array([[1,0],[s,np.sqrt(1-s*s)]]); M=np.kron(h,np.eye(2)); one=0
        for j,b in enumerate(B): P=np.zeros(2*N); P[2*b:2*b+2]=E[j]; M=M+(sg[j]-rho[b])*np.outer(P,P); h1=h.copy(); h1[b,b]=sg[j]; one+=A(h1)-A(h)
        m=max(m,abs(A(M)-2*A(h)-one))
    out.append(m)
ok2=out[-1]<.05*out[0]; print("2 partial coupling: largest coupling energy at distance 1,2,3,4,6:"," ".join("%.1e"%m for m in out))
# 3 inequality (S) on real lattices: every level |sigma| < g can be moved to an allowed level with an energy gain of at least delta
def en(S,t,U,mu): M=-np.broadcast_to(t,(len(S),)+t.shape).copy(); i=np.arange(len(t)); M[:,i,i]+=S; w=np.abs(np.linalg.eigvalsh(M)); return ((S+mu)**2).sum(1)/(2*U)-w.sum(1),w.min(1)
def step(s,b,t,U,mu,R0): S=np.repeat(s[None],len(R0)+1,0); S[1:,b]=R0; e,_=en(S,t,U,mu); k=1+int(e[1:].argmin()); return e[0]-e[k],R0[k-1]
ok3=True; rng=np.random.default_rng(777)
for L,U,g,dl in (((4,3),1.75,1.002,.002),((3,3),1.75,1.002,.002),((3,3,3),1.5,1.001,.0004)):
    t=torus(*L); N=len(t); R=np.r_[np.linspace(g,1.7*U,37),U]; R0=np.r_[R,-R]; worst=gap=adv=9; cnt=0
    for tr in range(150 if N<20 else 40):
        s=rng.uniform(-1.3,1.3,N)*U if tr%3 else rng.choice([-1,1],N)*rng.uniform(.9,1.3,N); mu=rng.uniform(-.3,.3) if tr%2 else rng.uniform(-1.2,1.2)
        for b in np.where(np.abs(s)<g)[0]: a,r=step(s,b,t,U,mu,R0); worst=min(worst,a); s[b]=r; cnt+=1
        gap=min(gap,en(s[None],t,U,mu)[1][0])
    for start in range(4):                                       # search for the worst surroundings
        s=rng.uniform(-2,2,N); s[0]=rng.uniform(-g,g); mu=rng.uniform(-.3,.3); c=step(s,0,t,U,mu,R0)[0]; st=.5
        for it in range(500 if N<20 else 250):
            q=s+st*rng.normal(size=N)*(rng.random(N)<.35); q[0]=np.clip(q[0],-g,g); m=mu+.3*st*rng.normal()*(rng.random()<.5); v=step(q,0,t,U,m,R0)[0]
            if v<c: s,mu,c=q,m,v
            else: st=max(st*.985,.002)
        adv=min(adv,c)
    ok3&=min(worst,adv)>=dl and gap>=g-1
    print("3 torus",L,"U=%g: %d repairs, smallest gain %.4f, in a search for the worst case %.4f (proved: %g); smallest final gap %.3f (proved: %.3f)"%(U,cnt,worst,adv,dl,gap,g-1))
print("RESULT test_static:","PASS" if ok1 and ok2 and ok3 else "FAIL")
