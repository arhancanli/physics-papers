# Lemma 1 without letters and without cut: two planes, every vertical bond summed over its signs 0,+1,-1, exact diagonalization, two groups (square of the trace), M = 1, face term K.
# G[i,j] = partition function with plane field i below and j above must be a positive matrix (so G_ij^2 <= G_ii G_jj), phases on the vertical bonds can only lower |G_ij|.
import numpy as np, itertools, resource, time
t0=time.time(); bad=0; rng=np.random.default_rng(11)
def say(ok,t):
    global bad; bad+=(not ok); print(('PASS ' if ok else 'FAIL ')+t,flush=True)
class Two:
    def __init__(s,n,bonds,faces):       # plane graph with n sites, bonds (x,y), faces = lists of bond numbers in the plane (even faces)
        s.n=n; s.b=bonds; s.f=faces; N=2*n; st=np.arange(2**N); up=np.array([[(x>>i)&1 for i in range(N)] for x in st]).sum(1); s.sec=[np.where(up==k)[0] for k in range(N+1)]
        s.pos=np.zeros(2**N,int)
        for q in s.sec: s.pos[q]=np.arange(len(q))
    def hop(s,x,y,k):                     # S+_x S-_y in the sector k
        q=s.sec[k]; m=np.zeros((len(q),len(q))); ok=((q>>y)&1==1)&((q>>x)&1==0); src=q[ok]; m[s.pos[src^(1<<x)^(1<<y)],s.pos[src]]=1; return m
    def Z(s,f1,f2,beta,K,lam=2.,h=0.,th=None,fixed=None,pairs=True):   # f = (phases, signs) of a plane; th phases of the 2n vertical bonds
        n=s.n; A1,c1=f1; A2,c2=f2; w={}
        for cv in ([fixed] if fixed is not None else itertools.product((0,1,-1),repeat=2*n)):
            p=1.
            for c in cv: p*=.5 if c==0 else .25
            lay=(cv[:n],cv[n:]); E=0.
            for l,(x,y) in enumerate(s.b):
                for q in lay: E+=c1[l]*c2[l]*q[x]*q[y]
            for fc in s.f: E+=np.prod([c1[l] for l in fc])+np.prod([c2[l] for l in fc])
            key=cv if th is not None else tuple(a+b for a,b in zip(*lay)); w[key]=w.get(key,0)+p*np.exp(beta*K/2*E)
        keys=list(w); W=np.array([w[k] for k in keys]); C=np.array(keys,float); tr=np.zeros(len(keys)); N=2*n
        for k in range(N+1):
            d=len(s.sec[k]); H=np.zeros((d,d),complex)
            for (A,c,o) in ((A1,c1,0),(A2,c2,n)):
                for l,(x,y) in enumerate(s.b): m=c[l]*np.exp(1j*A[l])*s.hop(x+o,y+o,k); H-=lam/2*(m+m.conj().T)
            ve=[]
            for v in range(C.shape[1]):
                m=(np.exp(1j*th[v]) if th is not None else 1)*s.hop(v%n,v%n+n,k); ve.append(-lam/2*(m+m.conj().T))
            ve=np.array(ve)
            for a in range(0,len(keys),200):
                e=np.linalg.eigvalsh(H[None]+np.tensordot(C[a:a+200],ve,1)); tr[a:a+200]+=np.exp(-beta*e+beta*h*(k-n)).sum(1)
        return float((W*tr**2).sum())
def gram(P,F,beta,K,**kw):
    G=np.array([[P.Z(F[i],F[j],beta,K,**kw) if i<=j else 0 for j in range(len(F))] for i in range(len(F))]); G=G+np.triu(G,1).T; d=1/np.sqrt(np.diag(G)); return d[:,None]*G*d[None,:]
tri=Two(3,[(0,1),(1,2),(2,0)],[]); sq=Two(4,[(0,1),(1,2),(2,3),(3,0)],[[0,1,2,3]])
# a) triangle, ALL 27 x 27 sign fields of the two planes summed (weights 1/2,1/4,1/4), fluxes f1, f2
def full(f1,f2,beta,h=0.):
    z=0.; cs=list(itertools.product((0,1,-1),repeat=3))
    for c1 in cs:
        for c2 in cs:
            if c1<c2 and f1==f2: continue
            p=np.prod([.5 if c==0 else .25 for c in c1+c2]); z+=p*(2 if (c1!=c2 and f1==f2) else 1)*tri.Z(([f1/3]*3,c1),([f2/3]*3,c2),beta,0.,h=h)
    return z
for beta,f1,f2 in ((1.,.9,-.5),):
    z=[full(f1,f2,beta),full(f1,f1,beta),full(f2,f2,beta)]; say(z[0]**2<=z[1]*z[2]*(1+1e-12),'triangle, all sign fields of both planes, fluxes %.1f, %.1f: Z12/sqrt(Z11 Z22) = %.6f'%(f1,f2,z[0]/np.sqrt(z[1]*z[2])))
# b) 2 x 2 plane, random phases and signs of the planes, K >= 0
def rnd(m): return (rng.uniform(-np.pi,np.pi,m),rng.choice([0,1,1,-1,-1],m))
for beta,K in ((1.,0.),(2.,.7),(3.,2.)):
    F=[rnd(4) for _ in range(5)]+[(np.zeros(4),np.ones(4))]; G=gram(sq,F,beta,K); e=np.linalg.eigvalsh(G); off=np.abs(G-np.eye(len(F))).max()
    say(e[0]>-1e-10,'2x2 planes, beta=%.0f, K=%.1f, six fields: smallest eigenvalue of the matrix G (diagonal 1) %.2e, largest quotient %.4f'%(beta,K,e[0],off))
# c) phases on the vertical bonds (triangle, K = 0)
r=[]
for _ in range(6):
    f,g=rnd(3),rnd(3); r.append(tri.Z(f,g,2.,0.,th=rng.uniform(-3,3,6))/np.sqrt(tri.Z(f,f,2.,0.)*tri.Z(g,g,2.,0.)))
say(max(r)<=1,'triangle, random phases on the six vertical bonds: quotients '+' '.join('%.4f'%x for x in r))
q0=[]
for _ in range(25): f,g=rnd(3),rnd(3); q0.append(tri.Z(f,g,2.,0.)/np.sqrt(tri.Z(f,f,2.,0.)*tri.Z(g,g,2.,0.)))
say(max(q0)<=1+1e-12,'25 random pairs of plane fields, triangle: largest quotient %.6f'%max(q0))
F=[rnd(4) for _ in range(5)]; e=np.linalg.eigvalsh(gram(sq,F,1.,-4.)); say(e[0]<-1e-4,'control, must fail: K = -4: smallest eigenvalue %.3f'%e[0])
F=[(np.zeros(4),np.array(c)) for c in ((1,1,1,1),(-1,1,1,-1))]; G=gram(sq,F,2.,0.,fixed=(-1,1,1,1,-1,1,1,1)); say(G[0,1]>1+1e-4,'control, must fail: vertical signs fixed (-1 at one site) and not summed: quotient %.3f'%G[0,1])
print('RESULT: '+('all passed' if not bad else 'FAILED'),' peak MB %.0f, %.0f s'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,time.time()-t0))
