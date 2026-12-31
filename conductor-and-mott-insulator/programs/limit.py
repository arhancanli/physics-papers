# Theorem 1 and the current after a pulse, tested on exact small systems (floating point; numpy, scipy).
#  1. two sites, density 1/2, by U(2) x U(N) duality: F_N/N and gap/N for N = 20, 60, 180 against the limit formula.
#  2. ring of three sites, density 1/3, by U(3) x U(N) duality (Gelfand-Tsetlin basis): the same for N = 6, 12, 18, 24.
#  3. ring of three: the current per colour and site after a smooth pulse of the vector potential, against dE(J e^{iA})/dA / 3.
# Hopping t = 1, interaction (u N/2) sum_x (n_x - nu N)^2.   usage: python limit.py [Nmax for part 3, default 24]
import numpy as np, sys, resource
from math import lgamma
import scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.optimize import minimize
ok=True; peak=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
def test(name,c,control=False):
    global ok
    if control: print('CONTROL %s: %s'%(name,'refused' if not c else 'ACCEPTED')); ok&=not c
    else: print('%s: %s'%(name,'ok' if c else 'FAIL')); ok&=bool(c)
    if peak()>280: print('FAIL memory'); sys.exit(1)
lse=lambda v: (lambda v: v.max()+np.log(np.exp(v-v.max()).sum()))(np.asarray(v))
H2=lambda x: -(x*np.log(x)+(1-x)*np.log(1-x))
# ---------- 1. two sites
def ldim2(N,a,b):
    lc=lambda k: -np.inf if k<0 or k>N else lgamma(N+1)-lgamma(k+1)-lgamma(N-k+1)
    x=lc(a)+lc(b); y=lc(a+1)+lc(b-1); return x+np.log1p(-np.exp(y-x)) if y>-np.inf else x
def F2(N,u,T,Q):
    M=N+Q; L=[]
    for b in range(max(0,M-N),M//2+1):
        a=M-b; j=(a-b)/2; m=np.arange(-j,j+1); D=u*N/2*((M/2+m-N/2)**2+(M/2-m-N/2)**2); o=-np.sqrt(np.maximum(j*(j+1)-m[:-1]*(m[:-1]+1),0))
        L.append(ldim2(N,a,b)+lse(-np.linalg.eigvalsh(np.diag(D)+np.diag(o,1)+np.diag(o,-1))/T))
    return -T*lse(L)
def rot2(K,u,Q,c=14):
    q=np.arange(-c,c+1); return np.linalg.eigvalsh(np.diag(u/2*(q**2+(Q-q)**2.))-K/2*(np.eye(2*c+1,k=1)+np.eye(2*c+1,k=-1)))[0]
def lim2(u,T,Q,factor=2.):          # factor 2 t P is the coupling of Theorem 1; the control uses another factor
    f=lambda p: rot2(factor*p,u,Q)-T*(H2(.5+p)+H2(.5-p)); g=np.r_[1e-12,np.linspace(.001,.4999,400)]; v=[f(p) for p in g]; i=int(np.argmin(v)); a,b=g[max(i-1,0)],g[min(i+1,len(g)-1)]
    for _ in range(40): x=a+.382*(b-a); y=b-.382*(b-a); a,b=(a,y) if f(x)<f(y) else (x,b)
    return min(f((a+b)/2),v[0]),(a+b)/2
print('1. two sites: columns N, F_N/N, gap/N; the last line of each block is the limit')
for u,T in ((.3,.3),(2.,.3),(6.,.5)):
    L=[lim2(u,T,Q)[0] for Q in (0,1,-1)]; G=L[1]+L[2]-2*L[0]; e=[]
    for N in (20,60,180):
        f=[F2(N,u,T,Q)/N for Q in (0,1,-1)]; g=f[1]+f[2]-2*f[0]; e.append((abs(f[0]-L[0]),abs(g-G),N)); print('  u=%.1f T=%.1f N=%3d  %.5f  %.5f'%(u,T,N,f[0],g))
    print('  u=%.1f T=%.1f limit  %.5f  %.5f   bond value %.4f'%(u,T,L[0],G,lim2(u,T,0)[1])); test('two sites u=%.1f, errors fall with N'%u,e[0][0]>e[1][0]>e[2][0] and e[0][1]>e[1][1]>e[2][1] and e[2][0]<.02 and e[2][1]<.02)
w=lim2(.3,.3,0,1.)[0]; test('two sites with coupling t P instead of 2 t P',abs(F2(180,.3,.3,0)/180-w)<.02,True)
# ---------- 2. ring of three
def irrep(l):
    l1,l2,l3=l; st=[(a,b,c) for a in range(l2,l1+1) for b in range(l3,l2+1) for c in range(b,a+1)]
    ix={s:i for i,s in enumerate(st)}; n=len(st); r1=[];c1=[];v1=[];r2=[];c2=[];v2=[]
    n1=np.array([s[2] for s in st]); n2=np.array([s[0]+s[1]-s[2] for s in st]); n3=sum(l)-n1-n2
    for (a,b,c),i in ix.items():
        if c<a: r1.append(ix[(a,b,c+1)]);c1.append(i);v1.append(np.sqrt((a-c)*(c-b+1.)))
        if a<l1: r2.append(ix[(a+1,b,c)]);c2.append(i);v2.append(np.sqrt((l1-a)*(a-l2+1.)*(a-l3+2.)*(a-c+1.)/((a-b+1.)*(a-b+2.))))
        if b<l2 and b<c: r2.append(ix[(a,b+1,c)]);c2.append(i);v2.append(np.sqrt((l1-b+1.)*(l2-b)*(b-l3+1.)*(c-b)/((a-b+1.)*(a-b))))
    A=sp.csr_matrix((v1,(r1,c1)),shape=(n,n)); B=sp.csr_matrix((v2,(r2,c2)),shape=(n,n)); return n1,n2,n3,A,B,(A@B-B@A).tocsr()
def lmult(l,N):
    c=[sum(1 for x in l if x>j) for j in range(l[0])]; return sum(np.log(N+i-j)-np.log(l[i]-j+cj-i-1) for j,cj in enumerate(c) for i in range(cj))
parts=lambda M,N: [(a,b,M-a-b) for a in range(min(M,N)+1) for b in range(min(a,M-a)+1) if 0<=M-a-b<=b]
def ham(I,N,u,A=0.):
    n1,n2,n3,X,Y,Z=I; w=np.exp(1j*A) if A else 1.; K=w*(X+Y+Z.T); return K+K.conj().T, u*N/2*((n1-N/3)**2+(n2-N/3)**2+(n3-N/3)**2)
def F3(N,Q,u,T):
    L=[]
    for l in parts(N+Q,N): K,D=ham(irrep(l),N,u); L.append(lmult(l,N)+lse(-np.linalg.eigvalsh(np.diag(D)-K.toarray())/T))
    return -T*lse(L)
class Rot:
    def __init__(s,Q,m=7):
        st=[(a,b,Q-a-b) for a in range(-m,m+1) for b in range(-m,m+1) if abs(Q-a-b)<=m]; ix={x:i for i,x in enumerate(st)}; n=len(st); s.D=np.array([(a*a+b*b+c*c)/2. for a,b,c in st]); s.U=[]
        for x,y in ((0,1),(1,2),(2,0)):
            M=np.zeros((n,n))
            for q,i in ix.items():
                p=list(q);p[x]+=1;p[y]-=1; j=ix.get(tuple(p))
                if j is not None: M[j,i]=1
            s.U.append(M)
    def E(s,K,u): return np.linalg.eigvalsh(np.diag(u*s.D).astype(complex)-sum((k*U+np.conj(k)*U.T)/2 for k,U in zip(K,s.U)))[0]
def lim3(u,T,Q,starts=3):            # all complex P with diagonal 1/3; K_b = 2 P_b
    R=Rot(Q,5); best=9; rng=np.random.default_rng(1)
    def f(v):
        P=np.eye(3,dtype=complex)/3; z=v[:3]+1j*v[3:]
        for k,(x,y) in enumerate(((0,1),(1,2),(2,0))): P[y,x]=z[k];P[x,y]=np.conj(z[k])
        p=np.linalg.eigvalsh(P)
        return 5+abs(p).max() if p[0]<0 or p[-1]>1 else R.E(2*z,u)-T*H2(np.clip(p,1e-15,1-1e-15)).sum()
    for k in range(starts):
        r=minimize(f,np.r_[np.full(3,(.27,.01,.15)[k%3]),np.zeros(3)]+.03*rng.normal(size=6)*(k>1),method='Nelder-Mead',options=dict(xatol=1e-6,fatol=1e-10,maxiter=1500))
        if r.fun<best: best=r.fun; arg=r.x
    return best,arg[:3]+1j*arg[3:]
a=irrep((7,4,1)); C=(a[3]@a[3].T-a[3].T@a[3]).toarray(); test('commutation relation of the representation',abs(C-np.diag(a[0]-a[1])).max()<1e-12)
e=np.repeat([-2.,1.,1.],6); z=np.zeros(7); z[0]=1
for x in e: z[1:]+=z[:-1]*np.exp(-x/.5)
test('free electrons, 6 colours, against the canonical recursion',abs(F3(6,0,0.,.5)+.5*np.log(z[6]))<1e-9)
print('2. ring of three, T=0.5: columns N, F_N/N, gap/N'); T=.5; Z={}
for u in (.3,5.):
    F0,Z[u]=lim3(u,T,0); G=lim3(u,T,1)[0]+lim3(u,T,-1)[0]-2*F0; e=[]
    for N in (6,12,18,24):
        f0=F3(N,0,u,T); g=(F3(N,1,u,T)+F3(N,-1,u,T)-2*f0)/N; e.append((N*(f0/N-F0),abs(g-G))); print('  u=%.1f N=%2d  %.5f  %.5f   N*(F_N/N-limit) = %.3f'%(u,N,f0/N,g,e[-1][0]))
    print('  u=%.1f limit %.5f  %.5f   |P_b| = %.5f'%(u,F0,G,abs(Z[u]).mean())); test('ring u=%.1f'%u,all(abs(x[0])<2.6 for x in e) and e[-1][1]<e[0][1])
# ---------- 3. current after a pulse A(t) = A1 sin^2(pi t/3) for t < 1.5, constant afterwards
print('3. ring of three, T=0.5: current per colour and site after the pulse'); R=Rot(0); Nm=int(sys.argv[1]) if len(sys.argv)>1 else 24
ramp=lambda s,A1: A1*np.sin(np.pi/2*min(s/1.5,1))**2
def dyn(N,u,A1,tm=5.,dt=.05,cut=2e-3,nv=40):
    rng=np.random.default_rng(8); S=[]
    for l in parts(N,N): K,D=ham(irrep(l),N,u); w=np.linalg.eigvalsh(np.diag(D)-K.toarray()); S.append((lmult(l,N)+lse(-w/T),l))
    lw=np.array([x[0] for x in S]); p=np.exp(lw-lw.max()); p/=p.sum(); grid=np.arange(0,tm,dt); out=np.zeros(len(grid)+1); tot=p[p>=cut].sum()
    for q,(_,l) in zip(p,S):
        if q<cut: continue
        I=irrep(l); K,D=ham(I,N,u); n=len(D); w,V=np.linalg.eigh(np.diag(D)-K.toarray()); b=np.exp(-(w-w[0])/(2*T)); k=b>1e-6
        X=V[:,k]*b[k] if k.sum()<=nv else V@(b[:,None]*(V.T@rng.choice([-1.,1.],(n,nv)))); del V; X=X/np.sqrt((X**2).sum())+0j
        for i,s in enumerate(grid):
            K,D=ham(I,N,u,ramp(s+dt/2,A1)); X=sla.expm_multiply(-1j*dt*(sp.diags(D)-K),X); w1=np.exp(1j*ramp(s+dt,A1)); out[i+1]+=q/tot*2*np.imag(np.vdot(X,w1*(I[3]+I[4]+I[5].T)@X))/N/3
        if peak()>280: print('FAIL memory'); sys.exit(1)
    return np.r_[grid,tm],out
for u,A1 in ((.3,.35),(5.,.35)):
    J=2*abs(Z[u]).mean(); J=J if J>1e-2 else 0.; h=1e-4; jl=(R.E([J*np.exp(1j*(A1+h))]*3,u)-R.E([J*np.exp(1j*(A1-h))]*3,u))/(2*h)/3; r=[]
    print('  u=%.1f limit current %.5f'%(u,jl))
    for N in (6,12,18,24):
        if N>Nm: continue
        t,o=dyn(N,u,A1); s=o[t>=1.6]; r.append((N,s.mean())); print('  u=%.1f N=%2d current %.5f, spread in time %.5f, peak %.0f MB'%(u,N,s.mean(),s.std(),peak()),flush=True)
        if N==Nm: print('  DATA u=%.1f N=%d '%(u,N)+' '.join('(%.2f,%.5f)'%x for x in zip(t[::5],o[::5])))
    if u<1:
        a=np.array(r[-3:]); fit=np.linalg.solve(np.c_[np.ones(len(a)),1/a[:,0],1/a[:,0]**2][:,:len(a)],a[:,1])[0]; print('  quadratic fit in 1/N: %.5f'%fit); test('current at small u: constant in time and near the limit',abs(fit/jl-1)<.03 and s.std()<2e-3*jl)
        test('current at small u decays',abs(o[-1])<.5*jl,True); test('current at small u without the rotors (g = 1)',abs(fit/(J*np.sin(A1))-1)<.03,True)
    else: test('current at large u small',abs(s).max()<3e-3)
print('peak %.0f MB'%peak()); print('RESULT ok' if ok else 'RESULT FAILED')
