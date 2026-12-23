# Tests of the lemmas and of both programs on systems small enough for independent diagonalisation. usage: small_tests.py PROG1BINARY
import sys, re, itertools, subprocess
import numpy as np
from scipy.sparse.linalg import eigsh, LinearOperator, cg
rng=np.random.default_rng(23); bad=0
def say(ok,s): global bad; bad+=not ok; print(('ok   ' if ok else 'FAIL ')+s,flush=True)
def spins(n): s=np.arange(1<<n); return s,[1-2*((s>>i)&1) for i in range(n)]
def ham(n,B,g,J=None):
    s,z=spins(n); H=np.zeros((1<<n,1<<n)); g=np.broadcast_to(g,n)
    for k,(a,b) in enumerate(B): H[s,s]-=(1 if J is None else J[k])*z[a]*z[b]
    for i in range(n): H[s,s^(1<<i)]-=g[i]
    return H
def flow(n,B,g,u,v,cut=None): # time integral of <Z_u(0) Z_v(t)>, with the line of site cut severed at time 0
    E,V=np.linalg.eigh(ham(n,B,g)); psi=V[:,0]; s,z=spins(n); L=psi if cut is None else (psi+psi[s^(1<<cut)])/2
    a=V.T@(L*z[u]); b=V.T@(z[v]*psi); k=E-E[0]>1e-9; return 2*np.sum(a[k]*b[k]/(E[k]-E[0]))/(L@psi)
def graph(S): S=list(S); return S,[(i,j) for i,p in enumerate(S) for j,q in enumerate(S) if i<j and sum(abs(a-b) for a,b in zip(p,q))==1]
# 1. exit inequality with cut (Lemma 4.1), integrated over the time of the target, all connected-or-not S of size <= 4 (random selection)
w1=w0=9.; red=cnt=0
for La in (list(itertools.product(range(3),range(3))),list(itertools.product(range(2),range(4)))):
    P,B=graph(La); n=len(P); adj=lambda a,b:(min(a,b),max(a,b)) in B
    for g in (0.7,1.5,3.0):
        full=[[flow(n,B,g,u,y) for y in range(n)] for u in range(n)]; cutc={(z,w):[flow(n,B,g,z,y,cut=w) for y in range(n)] for z in range(n) for w in range(n) if adj(z,w)}
        for u in range(n):
            for r in (0,1,2,3):
                for ext in itertools.combinations([i for i in range(n) if i!=u],r):
                    if rng.random()>0.35: continue
                    S=(u,)+ext; Q,BS=graph([P[i] for i in S]); cs=[flow(len(S),BS,g,0,k) for k in range(len(S))]; ex=[(k,w,z) for k,w in enumerate(S) for z in range(n) if z not in S and adj(z,w)]
                    for y in range(n):
                        if y in S: continue
                        a=sum(cs[k]*cutc[z,w][y] for k,w,z in ex)/full[u][y]; b=sum(cs[k]*full[z][y] for k,w,z in ex)/full[u][y]; cnt+=1; w1=min(w1,a); w0=min(w0,b); red+=0.8*a<1
say(w1>=1 and w0>=w1,f'exit inequality: {cnt} cases, smallest right/left {w1:.4f} with cut, {w0:.4f} without')
say(red>100,f'altered exit inequality (right side times 0.8) is violated in {red} cases')
# 2. gap lemma (Lemma 6.1)
mn=9.
for _ in range(300):
    n=int(rng.integers(2,7)); B=[(int(rng.integers(0,i)),i) for i in range(1,n)]+[e for e in itertools.combinations(range(n),2) if rng.random()<.3]; H=ham(n,B,np.exp(rng.normal(0,1.2,n)),np.exp(rng.normal(0,1,len(B)))); h=1<<(n-1); s=np.arange(h); f=(1<<n)-1-s
    e=np.linalg.eigvalsh(H[np.ix_(s,s)]+H[np.ix_(s,f)]); o=np.linalg.eigvalsh(H[np.ix_(s,s)]-H[np.ix_(s,f)]); mn=min(mn,(e[1]-e[0])/(o[0]-e[0]))
say(mn>=1,f'gap lemma: 300 random ferromagnets, smallest (second even - E0)/(lowest odd - E0) = {mn:.3f}')
# 3. infrared bound, first moment and comparison with clusters on tori; 4. the decoupled inequality of arXiv 1202.2237
def torus(L,d,g):
    P=list(itertools.product(range(L),repeat=d)); ix={p:k for k,p in enumerate(P)}; n=len(P); s=np.arange(1<<n); z=(1-2*((s[:,None]>>np.arange(n))&1)).astype(np.int8); D=np.zeros(1<<n)
    for p in P:
        for a in range(d): q=list(p); q[a]=(q[a]+1)%L; D-=z[:,ix[p]]*z[:,ix[tuple(q)]].astype(float)
    A=LinearOperator((1<<n,)*2,matvec=lambda v:D*v.ravel()-g*sum(v.ravel()[s^(1<<i)] for i in range(n)),dtype=float); E,V=eigsh(A,k=1,which='SA',tol=1e-12); return P,ix,z,A,E[0],V[:,0]
s1=s2=0.; me=0.
for L,d,g in ((6,1,1.),(10,1,1.),(4,2,1.5),(4,2,2.79),(4,2,3.249)):
    P,ix,z,A,e,f=torus(L,d,g); x=f@f[np.arange(len(f))^1]
    for k in P:
        if not any(k): continue
        q=2*np.pi*np.array(k)/L; lam=2*np.sum(1-np.cos(q)); h=np.cos(np.array(P)@q); v=(z@h)*f; y,_=cg(LinearOperator(A.shape,matvec=lambda u:A.matvec(u)-e*u.ravel(),dtype=float),v,rtol=1e-10); nh=h@h
        s1=max(s1,v@v/nh/np.sqrt(g*x/lam)); s2=max(s2,v@y/nh*2*lam); me=max(me,abs((v@A.matvec(v)-e*(v@v))/nh-2*g*x))
say(s1<=1 and s2<=1 and me<1e-8,f'infrared bound: largest S(k)/bound {s1:.4f}, largest time-integrated ratio {s2:.4f}, first moment error {me:.0e}')
P,ix,z,A,e,f=torus(4,2,2.75); p=f*f; E=sum(z[:,ix[q]].astype(float) for q in ((1,0),(3,0),(0,1),(0,3))); r=min(p@(z[:,l]*E/np.hypot(2.75,E))/(p@(z[:,l]*z[:,0].astype(float))) for l in range(1,16))
say(abs(r-0.9465)<1e-4,f'4 x 4 torus, g = 2.75: right/left of the decoupled inequality of arXiv 1202.2237 is {r:.4f}, below 1')
P,ix,z,A,e,f=torus(4,2,2.79); x=f@f[np.arange(len(f))^1]; Q9,B9=graph(list(itertools.product(range(3),repeat=2))); w,V=np.linalg.eigh(ham(9,B9,2.79)); c=V[:,0]; s9,z9=spins(9); xc=c@c[s9^16]; pc=(c*c)@(z9[4]*z9[3]); pt=(f*f)@(z[:,0]*z[:,ix[0,1]].astype(float))
say(x<=xc and pt>=pc,f'4 x 4 torus against free 3 x 3 cluster, g = 2.79: <X> {x:.4f} <= {xc:.4f}, <ZZ> {pt:.4f} >= {pc:.4f}')
# 5. both programs against full diagonalisation; 6. chain at its exact critical field 1
def progs(cases):
    I=subprocess.run([sys.executable,'-I','-B','clusters.py',*cases],capture_output=True,text=True).stdout; F=subprocess.run([sys.argv[1]],input=I,capture_output=True,text=True).stdout
    return [L for L in (subprocess.run([sys.executable,'-I','-B','bounds1.py'],input=F,capture_output=True,text=True).stdout+subprocess.run([sys.executable,'-I','-B','prog2.py',*cases],capture_output=True,text=True).stdout).splitlines() if L[:2] in('P1','P2')]
num=lambda L,k:[float(v) for v in re.findall(k+r'<?>?= (\S+)',L)]
for g in (1.7,3.249):
    n=9; nx=[4-sum(i in b for b in B9) for i in range(n)]; w,V=np.linalg.eigh(ham(9,B9,g)); c=V[:,0]; ex=[c@c[s9^16],(c*c)@(z9[4]*z9[3]),(c*c)@(z9[4]*z9[0])]+[sum(nx[v]*flow(9,B9,g,4,v,cut=k) for v in range(9)) for k in (None,3)]
    for L in progs([f'square9:{g}:f']): got=num(L,'X')+num(L,'G')+num(L,'flow')+num(L,'flowcut'); say(len(got)==5 and max(abs(a-b) for a,b in zip(got,ex))<1e-7,f'{L[:2]} 3 x 3 cluster, g = {g}: agrees with full diagonalisation (flow {ex[3]:.6f}, with cut {ex[4]:.6f})')
R=progs([f'chain{k}:1:f' for k in (3,5,7,9,11,13)]); say(len(R)==12 and all(num(L,'flowcut')[0]>1 for L in R),'chain at its exact critical field 1, 3 to 13 sites: flow with cut '+', '.join(f"{num(L,'flowcut')[0]:.3f}" for L in R[:6])+' (never below 1)')
print('SMALL TESTS:', 'ALL PASSED' if not bad else f'{bad} FAILED'); sys.exit(bad>0)
