# flux.py  FLOATING POINT. The spinons: which Z2 field is best, at T = 0 and T > 0; the matrix inequality behind it; spectrum; the amplitude F of a bare pair. Controls must fail.
import numpy as np, resource, sys
rng=np.random.default_rng(5); FAIL=[]
def say(ok,txt): print(('ok   ' if ok else 'BAD  ')+txt); FAIL.extend([] if ok else [txt])
t3=np.diag([1.,-1]);t1=np.array([[0,1.],[1,0]])
def bdg(L,u,hop=1.,de=1.,ey=-1):                                            # u[0]: x bonds, u[1]: y bonds; blocks u_l (hop tau3 + eta_l de tau1)
    V=L*L;H=np.zeros((V,2,V,2));x,y=np.divmod(np.arange(V),L)
    for d,(a,b,e) in enumerate((((x+1)%L,y,1),(x,(y+1)%L,ey))):
        w=a*L+b;M=u[d].ravel()[:,None,None]*(hop*t3+e*de*t1)
        for s in (0,1):
            for r in (0,1): H[np.arange(V),s,w,r]+=M[:,s,r];H[w,s,np.arange(V),r]+=M[:,s,r]
    return H.reshape(2*V,2*V)
def F0(L,u,T=0,**k):                                                         # free energy of H_f(u), w = 1
    e=np.linalg.eigvalsh(bdg(L,u,**k)); return -.5*abs(e).sum() if T==0 else -T*np.logaddexp(e/2/T,-e/2/T).sum()
one=lambda L:np.ones((2,L,L))
def hol(L,a,b): u=one(L);u[0,-1]*=a;u[1,:,-1]*=b;return u
def allflux(L): u=one(L);u[1]*=np.where(np.arange(L)%2,-1.,1.)[:,None];return u
def scan(L,n,T=0,greedy=1,**k):                                              # lowest F(u)-F(1) over holonomies, random fields, greedy descents; and the flux on every face
    e0=F0(L,one(L),T,**k); h=[F0(L,hol(L,a,b),T,**k)-e0 for a,b in ((-1,1),(1,-1),(-1,-1))]
    r=min(F0(L,np.where(rng.random((2,L,L))<rng.choice([.01,.05,.2,.5]),-1.,1.),T,**k)-e0 for _ in range(n)); g=9e9
    for _ in range(greedy):
        u=np.where(rng.random((2,L,L))<.3,-1.,1.);e=F0(L,u,T,**k)-e0
        for q in np.concatenate([rng.permutation(u.size) for _ in range(2)]):
            u.flat[q]*=-1;e2=F0(L,u,T,**k)-e0
            if e2<e-1e-10: e=e2
            else: u.flat[q]*=-1
        g=min(g,e)
    return np.array(h),r,g,F0(L,allflux(L),T,**k)-e0
# 1. lemma: 2 f(h(A,B)) <= f(h(A,-A)) + f(h(-B,B)), f = tr|.| and f = tr log 2cosh; complex hermitian A, B, diagonal D >= 0
def tr(f,A,B,D): return f(np.linalg.eigvalsh(np.block([[A,D],[D,B]]))).sum()
bad=wrong=0; fs=(abs,lambda e:np.logaddexp(e,-e),lambda e:np.logaddexp(4*e,-4*e))
for n in range(3000):
    m=rng.integers(1,6);A,B=[(lambda X:X+X.conj().T)((rng.normal(size=(m,m))+1j*rng.normal(size=(m,m)))*rng.choice([.2,1,3])) for _ in 'ab'];D=np.diag(rng.random(m)*rng.choice([0,1,3],m))
    for f in fs: bad+=2*tr(f,A,B,D)>tr(f,A,-A,D)+tr(f,-B,B,D)+1e-9; wrong+=2*tr(f,A,B,D)>tr(f,A,A,D)+tr(f,B,B,D)+1e-9
say(bad==0,f'matrix inequality: {bad} violations in 9000 cases'); say(wrong>100,f'CONTROL without the minus sign in the mirror image: {wrong} violations')
# 2. best field
for L,n,T in ((6,300,0),(6,100,.4),(6,100,1.5),(10,30,0)):
    h,r,g,a=scan(L,n,T,1 if L==6 else 0); say(min(h.min(),r,g,a)>-1e-9,f'L={L} T={T}: F(u)-F(1): holonomies {np.round(h,4)}, lowest random {r:.4f}, greedy end {g if g<9e9 else float("nan"):.4f}, u = -1 on every face {a:.3f}')
for L in (4,8): h,r,g,a=scan(L,5,0,0); say(h.min()<-.1,f'CONTROL L={L} = 0 mod 4: holonomies {np.round(h,3)} are lower than u = 1')
h,r,g,a=scan(6,60,0,1,ey=1); say(min(r,g)<-1,f'CONTROL eta = +1 on all bonds: lowest random {r:.2f}, greedy end {g:.2f}')
h,r,g,a=scan(6,60,0,1,de=1/14); say(a<-1,f'CONTROL v_F/v_D = 14: u = -1 on every face {a:.2f} ({a/36:.3f} per face), greedy end {g:.2f}')
h,r,g,a=scan(6,60,0,1,de=1/2); say(h.min()<-.01,f'CONTROL v_F/v_D = 2: holonomies {np.round(h,3)} (flux on every face {a:.2f})')
for L in (14,30,62): h=[F0(L,hol(L,a,b))-F0(L,one(L)) for a,b in ((-1,1),(-1,-1))] if L<20 else None; (print('     holonomies times L, L=%d:'%L,np.round(np.array(h)*L,3)) if h else None)
# 3. spectrum
L=10;k=2*np.pi*np.arange(L)/L;cx,cy=np.meshgrid(np.cos(k),np.cos(k));E=np.sqrt(8*(cx**2+cy**2)).ravel();e=np.linalg.eigvalsh(bdg(L,one(L)))
say(abs(np.sort(np.r_[E,-E])-e).max()<1e-10 and abs(E.min()-4*np.sin(np.pi/L))<1e-12,f'E(k) = 2 sqrt2 sqrt(cos^2 kx + cos^2 ky), L=10, lowest 4 sin(pi/L) = {E.min():.5f}')
L=102;k=2*np.pi*np.arange(L)/L;K=np.stack(np.meshgrid(k,k),-1).reshape(-1,2);Ek=np.sqrt(8*(np.cos(K)**2).sum(1));near=lambda q:np.hypot(*(np.arcsin(np.minimum(1,abs(np.cos(q)))).T));R=near(K);c1=c2=9.
for i in rng.integers(0,L*L,300):                                            # momenta used in the bound for W_k: omega = w r(k)
    low=K[Ek<=R[i]];d=(K[i]-low+np.pi)%(2*np.pi)-np.pi;c1=min(c1,Ek[i]/R[i]);c2=min([c2]+list(np.hypot(*d.T)/R[i]))
say(c1>1.8 and c2>.44,f'L=102, omega = w r(k): E(k)/omega >= {c1:.3f}, distance of k from every momentum p with E(p) <= omega is >= {c2:.3f} r(k) (proof: 0.44)')
# 4. F: Fock space of 4 vertices (L = 2, every bond twice): F = -(2 p (1-al/2)^2 + 4 al^2 p^3) with p = mean sqrt(cos^2+cos^2)/(4 sqrt2) = 1/4
al=1-2**-.5; n=8;I=np.eye(2);Z=np.diag([1.,-1]);a=np.array([[0,1.],[0,0]])
def jw(i):
    M=np.eye(1)
    for j in range(n): M=np.kron(M,Z if j<i else a if j==i else I)
    return M
f=[jw(i) for i in range(n)];v=lambda x,y,s:2*(2*(x%2)+y%2)+s;H=np.zeros((256,256));B=[]
for x in (0,1):
    for y in (0,1):
        for dx,dy,eta in ((1,0,1),(0,1,-1)):
            i,j=[v(x,y,s) for s in (0,1)],[v(x+dx,y+dy,s) for s in (0,1)]; X=f[i[0]].T@f[j[0]]+f[i[1]].T@f[j[1]]+eta*(f[i[0]].T@f[j[1]].T-f[i[1]].T@f[j[0]].T); H+=X+X.T;B.append((i,j,eta))
ev,U=np.linalg.eigh(H);psi=U[:,0];g=lambda i,s:f[i[s]]@(np.eye(256)-al*f[i[1-s]].T@f[i[1-s]])
val=[eta*psi@(g(j,1)@g(i,0)-g(j,0)@g(i,1))@psi for i,j,eta in B];form=lambda p:-(2*p*(1-al/2)**2+4*al**2*p**3)
say(abs(ev[0]+16)<1e-9 and ev[1]-ev[0]>1 and np.ptp(val)<1e-9 and abs(val[0]-form(.25))<1e-9,f'bare pair in the ground state of 4 vertices: eta F = {val[0]:.9f} on all bonds, formula {form(.25):.9f}')
for L in (6,10,50,402): k=2*np.pi*np.arange(L)/L;r=np.sqrt(np.cos(k)[:,None]**2+np.cos(k)[None]**2);p=r.mean()/32**.5;print(f'     L={L}: p = {p:.5f}, F = {form(p):.5f}, F^2 = {form(p)**2:.5f}, E_f/V = {-8**.5*r.mean():.5f} w, 8 pi n(w/2)/(w/2)^2 = {(8**.5*r<=.5).mean()*32*np.pi:.3f}')
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('flux.py:','FAILED' if FAIL else 'all checks passed'); sys.exit(bool(FAIL))
