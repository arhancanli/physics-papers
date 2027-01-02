"""tests.py SRC a : mirror inequality on two mirrored plaquettes, hops through general link matrices; two controls that must fail.
tests.py SRC b : G(theta) of the two-plaquette cell (U=2, t2=.01) and upper estimates of g_cell^2 (floating point)
tests.py SRC c : Lemma U on two plaquettes at small coupling: (e(a)-e(0)-G(a))/a^2 must go to a limit >= 0 as the coupling goes to 0."""
import sys; sys.path.insert(0,sys.argv[1])
from cells import *
import cells
U=2.; nu=(E(2,U,0)-E(4,U,0))/2; secs=[(a,b) for a in range(2,7) for b in range(2,a+1) if a-b<=1 and a+b in (6,7,8,9,10)]
k4=[(-1)**i for i in range(4)]; rng=np.random.default_rng(11)
def H2(a1,a2,M):
    T=np.zeros((8,8),complex); T[:4,:4]=ring(a1,nu); T[4:,4:]=ring(a2,-nu); T[:4,4:]=-M; T[4:,:4]=-M.conj().T; return T
if sys.argv[2]=='a':
    tp=.15
    def run(name,M0,ph,count=6):
        out=[]
        for m in range(count):
            a=rng.uniform(-3,3,2); F=lambda p,q,M:Emin(H2(p,q,M),U,secs)
            out.append(F(a[0],a[1],tp*M0*ph())-(F(a[0],a[0],tp*M0)+F(a[1],a[1],tp*M0))/2)
        print(name,' '.join('%.5f'%x for x in out),' violated %d of %d'%(sum(x<-1e-8 for x in out),count),flush=True)
    run('equivalent sites, phases differ from site to site:',np.diag(k4),lambda:np.diag(np.exp(1j*rng.uniform(-3,3,4))))
    run('CONTROL flux 0 between the cells:',np.eye(4),lambda:np.diag(np.exp(1j*rng.uniform(-3,3,4))))
    w=np.ones(4)/2; C0=np.outer(w,w*np.array(k4))
    run('one contact orbital, one common phase:',C0,lambda:np.exp(1j*rng.uniform(-3,3)))
    run('CONTROL one contact orbital, different phases inside the bond:',C0,lambda:np.exp(1j*rng.uniform(-3,3,(4,4))))
if sys.argv[2]=='b':
    t2=.01
    def low(al1,al2,ru,N):
        T=np.zeros((8,8),complex); T[:4,:4]=ring(al1); T[4:,4:]=ring(al2)
        for j in range(4): T[j,4+j]=-t2*np.exp(1j*ru[j]); T[4+j,j]=-t2*np.exp(-1j*ru[j])
        a=(N+1)//2; return sector(8,T,U,a,N-a)[0]
    z=[0]*4; e8=low(0,0,z,8); e6=low(0,0,z,6); n2=(e6-e8)/2
    def Gg(a1,a2,ru): return min(low(a1,a2,ru,N)+(N-8)*n2-e8 for N in (4,5,6,7,8))
    def b2(a1,a2,ru): s=[a1/4-a2/4-ru[j]+ru[(j+1)%4] for j in range(4)]; return a1*a1+a2*a2+sum(x*x for x in s)   # flux of the side faces; sum s = a1-a2
    best=[]
    for a in (.02,.03,.04,.05,.06,.07,.08,.09,.1,.12):
        for name,(x,y) in (('equal',(a,a)),('one',(a,a/5)),('opposite',(a,-a))):
            g=Gg(x,y,z); best.append((b2(x,y,z)/(-2*g) if g<0 else 9e9,name,a,g))
    best.sort(); print('U=2 t2=.01: smallest |b|^2/(-2G):',' '.join('%s a=%.2f: %.4f;'%(q[1],q[2],q[0]) for q in best[:5]))
    x=best[0]; base=x[2]; r=[]
    for m in range(12):
        d=rng.normal(size=6)*base*.25; p=(base+d[0],(base if x[1]=='equal' else base/5)+d[1],list(d[2:]))
        g=Gg(*p); r.append(b2(*p)/(-2*g) if g<0 else 9e9)
    print('12 random fluxes near it, sides included: smallest %.4f (a smaller value than above would be a better flux)'%min(r)); print('small flux, G/a^2 with a=.005 equal: %.4f'%(Gg(.005,.005,z)/.005**2))
if sys.argv[2]=='c':
    G1=lambda a:min([0]+[E(N,U,a)+N*nu-E(4,U,0)-4*nu for N in (2,3,4)])
    for tp in (.0025,.005,.01,.02):
        F=lambda a:Emin(two(a,a,nu,-nu,LINKS['four equivalent, pi'],tp,[0]*4),U,secs)/2
        f0=F(0.); print("coupling %.4f: "%tp,' '.join('a=%.2f: %.4f'%(a,(F(a)-f0-G1(a))/a**2) for a in (.02,.03,.1)),flush=True)
print('peak MB %.0f'%peak())
