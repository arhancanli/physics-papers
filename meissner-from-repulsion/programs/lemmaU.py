"""Test of Lemma U on two mirrored cells (hops between equivalent sites, flux pi in the squares between the cells).
(1) the operator P T R J R T P (ring current J of the first cell between two hops, R = resolvent, flux 0) on the four pair states:
    must vanish for a ring with its mirror symmetry; CONTROL: ring with four different site energies, must not vanish.
(2) energy per cell e(a)-e(0) at uniform flux a against the lowest energy of a single cell at the same flux."""
import sys; sys.path.insert(0,sys.argv[1])
from cells import *
def current(cell):
    T=np.zeros((8,8),complex); o=4*cell
    for i in range(4): j=(i+1)%4; T[o+i,o+j]=-1j/4; T[o+j,o+i]=1j/4
    return T
def realvec(z): z=z*np.exp(-1j*np.angle(z.flat[np.argmax(abs(z))])); assert abs(z.imag).max()<1e-9; return z.real
def test(eps,U=2.):
    Eps=np.diag(eps).astype(complex); g={}; e={}
    for N in (2,4):
        w,v=sector(4,ring(0)+Eps,U,N//2,N//2,True); e[N]=w[0]; g[N]=realvec(v[0])
    nu=(e[2]-e[4])/2
    for N in (4,6):
        w,v=sector(4,ring(0)-Eps,U,N//2,N//2,True); g['m',N]=realvec(v[0])
    links=LINKS['four equivalent, pi']; B4={k:basis(4,k) for k in range(5)}
    def prod(p,q):
        a={0:1,1:2}[p]; b={0:2,1:3}[q]; B8=basis(8,a+b); ix={x:i for i,x in enumerate(B8)}; M=np.zeros((len(B8),)*2)
        r=np.array([[ix[s|(t<<4)] for t in B4[b]] for s in B4[a]])
        for i in range(len(B4[a])):
            for j in range(len(B4[a])): M[np.ix_(r[i],r[j])]=g[2*a][i,j]*g['m',2*b]
        return M,a+b
    T0=two(0,0,nu,-nu,links,0,[0]*9); T0[:4,:4]+=Eps; T0[4:,4:]-=Eps
    V=two(0,0,0,0,links,1,[0]*9)-two(0,0,0,0,links,0,[0]*9); X={}
    for p in (0,1):
        for q in (0,1):
            M,k=prod(p,q); Ta=hop(8,k,T0).real; Va=hop(8,k,V).real; D=U*docc(8,k,k)+U*(2-k)
            h=lambda v:Ta@v+v@Ta.T+D*v; E0=(M*h(M)).sum(); assert abs(h(M)-E0*M).max()<1e-8
            r=Va@M+M@Va.T; n=M.shape[0]
            x,info=cg(LinearOperator((n*n,n*n),matvec=lambda v:(h(v.reshape(n,n))-E0*v.reshape(n,n)).ravel(),dtype=float),r.ravel(),rtol=1e-11,maxiter=4000); assert info==0
            X[p,q]=(x.reshape(n,n),k)
    out=np.zeros((4,4),complex); S=[(0,0),(0,1),(1,0),(1,1)]
    for i,s in enumerate(S):
        for j,t in enumerate(S):
            if X[s][1]==X[t][1]:
                J=hop(8,X[s][1],current(0)); out[i,j]=(X[s][0]*(J@X[t][0]+X[t][0]@J.T)).sum()
    return abs(out).max(),np.round(out[1,2],4),sum((X[s][0]**2).sum() for s in S)
print('(1) ring: largest entry %.2e, <01|..|10> %s, size %.1f'%test([0,0,0,0]),flush=True)
print('(1) CONTROL, site energies 0,.1,.25,-.05: largest entry %.2e, <01|..|10> %s, size %.1f'%test([0,.1,.25,-.05]),flush=True)
U=2.; nu=(E(2,U,0)-E(4,U,0))/2; secs=[(a,b) for a in range(2,7) for b in range(2,a+1) if a-b<=1 and a+b in (6,7,8,9,10)]
def single(a): return min([E(N,U,a)+N*nu for N in (2,3,4)])-(E(4,U,0)+4*nu)
for tp in (.02,.05):
    F=lambda a:Emin(two(a,a,nu,-nu,LINKS['four equivalent, pi'],tp,[0]*4),U,secs)/2
    f0=F(0.); print("(2) t'=%.2f "%tp,' '.join('a=%.2f: %.5f (one cell %.5f, diff/a^2 %.3f)'%(a,F(a)-f0,single(a),(F(a)-f0-single(a))/a**2) for a in (.01,.02,.04,.1,.5)),flush=True)
print('peak MB %.0f'%peak())
