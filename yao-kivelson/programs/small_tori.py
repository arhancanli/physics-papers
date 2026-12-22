"""Physical lowest energies on small tori of the star lattice (H of eq. (1.1), J=1, x=J'/J). Shares no code with the certificate programs.
A[jk]=2 chi_t on a triangle bond taken counterclockwise (edge colours 1,3,2), 2 x s_b on an outer bond from up to down. v_p = prod_{b at p} s_b prod_{t at p} chi_t.
A vacuum is physical iff prod_b s_b (-1)^{3 L1 L2} sgn Pf A = prod_t chi_t (sites ordered b+,b-); otherwise the lowest physical state has one more fermion.
Usage: small_tori.py check | table | even"""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools, sys, time
class T:
    def __init__(s,L1,L2):
        s.L1,s.L2=L1,L2; s.n=n=L1*L2; c=lambda i,j:(i%L1)*L2+j%L2; s.c=c; s.N=6*n
        up=lambda q,a:6*q+a; dn=lambda q,a:6*q+3+a                                      # a = colour-1
        s.tri=[]; s.out=[]                                                              # (triangle, j, k) counterclockwise; (up, down) per edge, edge index = 3*cell+colour
        for q in range(n):
            for t,f in ((2*q,up),(2*q+1,dn)): s.tri+=[(t,f(q,0),f(q,2),1),(t,f(q,2),f(q,1),0),(t,f(q,1),f(q,0),2)]       # last entry: colour of the bond = third edge
        s.star=[[] for _ in range(n)]; s.tp=[[] for _ in range(n)]
        for i in range(L1):
            for j in range(L2):
                q=c(i,j); s.out+=[(up(q,0),dn(c(i,j-1),0)),(up(q,1),dn(c(i-1,j),1)),(up(q,2),dn(q,2))]
                for a,(p,r) in enumerate(((q,c(i+1,j)),(q,c(i,j+1)),(c(i+1,j),c(i,j+1)))): s.star[p].append(3*q+a); s.star[r].append(3*q+a)
                for p in (q,c(i+1,j),c(i,j+1)): s.tp[p].append(2*q)
                for p in (c(i+1,j),c(i+1,j+1),c(i,j+1)): s.tp[p].append(2*q+1)
        s.star=np.array(s.star); s.tp=np.array(s.tp); s.tri=np.array(s.tri); s.out=np.array(s.out)
        s.perm=s.out.reshape(-1)                                                        # order b1+,b1-,b2+,b2-,...
        s.loop=[[3*c(i,0) for i in range(L1)],[3*c(0,j)+1 for j in range(L2)]]           # closed lines of unit edges in the directions a1, a2
    def A(s,x,chi,sb):
        A=np.zeros((s.N,s.N)); t,j,k=s.tri[:,0],s.tri[:,1],s.tri[:,2]; np.add.at(A,(j,k),2.*chi[t]); np.add.at(A,(k,j),-2.*chi[t])
        j,k=s.out.T; np.add.at(A,(j,k),2*x*sb); np.add.at(A,(k,j),-2*x*sb); return A
    def v(s,chi,sb): return np.prod(sb[s.star],1)*np.prod(chi[s.tp],1)
    def ndef(s,chi,sb): return int((s.v(chi,sb)<0).sum()+(chi[s.out[:,0]//3]!=chi[s.out[:,1]//3]).sum())
    def gauge(s,chi,v,h=(0,0)):                                                         # strings of edges move the flux
        sb=np.ones(3*s.n,int); bad=np.nonzero(s.v(chi,sb)!=v)[0]; assert len(bad)%2==0
        for p,q in zip(bad[::2],bad[1::2]):
            (i,j),(k,l)=divmod(p,s.L2),divmod(q,s.L2)
            while i<k: sb[3*s.c(i,j)]*=-1; i+=1
            while j<l: sb[3*s.c(i,j)+1]*=-1; j+=1
            while j>l: j-=1; sb[3*s.c(i,j)+1]*=-1
        for a in (0,1):
            if h[a]: sb[s.loop[a]]*=-1
        assert (s.v(chi,sb)==v).all(); return sb
    def physical(s,x,chi,sb,A=None,rule=1):
        A=s.A(x,chi,sb) if A is None else A
        return rule*np.prod(sb)*(-1)**(3*s.n)*pfsign(A[np.ix_(s.perm,s.perm)])==np.prod(chi)
    def low(s,x,chi,sb):
        A=s.A(x,chi,sb); e=np.sort(np.abs(np.linalg.eigvalsh(1j*A)))[::2]
        return -e.sum()/2+(0. if e[0]<1e-9 or s.physical(x,chi,sb,A) else e[0])
def pfsign(A):                                                                          # skew Gaussian elimination with pivoting
    A=A.copy(); sg=1
    for k in range(0,len(A),2):
        j=k+1+int(np.argmax(np.abs(A[k,k+1:])))
        if j!=k+1: A[[k+1,j]]=A[[j,k+1]]; A[:,[k+1,j]]=A[:,[j,k+1]]; sg=-sg
        p=A[k,k+1]; sg*=1 if p>0 else -1; b,c=A[k,k+2:].copy(),A[k+1,k+2:].copy(); A[k+2:,k+2:]+=(np.outer(c,b)-np.outer(b,c))/p   # Schur complement
    return sg
HOL=list(itertools.product((0,1),repeat=2))
def vacuum(S,x): o=np.ones(2*S.n,int); return min(S.low(x,o,S.gauge(o,np.ones(S.n,int),h)) for h in HOL)
def spinH(S,x):
    import scipy.sparse as sp
    P=[sp.csr_matrix(np.array(m)) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
    def two(j,k,a):
        j,k=sorted((j,k)); return sp.kron(sp.kron(sp.kron(sp.identity(2**j),P[a]),sp.kron(sp.identity(2**(k-j-1)),P[a])),sp.identity(2**(S.N-k-1)),format='csr')
    H=sum(two(j,k,a) for t,j,k,a in S.tri)
    for b,(j,k) in enumerate(S.out): H=H+x*two(j,k,b%3)
    return H
def levels(S,x,rule=1,maxf=99):
    out=[]
    for chi in itertools.product((1,-1),repeat=2*S.n):
        chi=np.array(chi)
        for v in itertools.product((1,-1),repeat=S.n):
            v=np.array(v)
            if np.prod(v)!=np.prod(chi): continue
            for h in HOL:
                sb=S.gauge(chi,v,h); A=S.A(x,chi,sb); e=np.sort(np.abs(np.linalg.eigvalsh(1j*A)))[::2]
                p=0 if S.physical(x,chi,sb,A,rule) else 1
                for r in range(p,min(len(e),maxf)+1,2): out+=[-e.sum()/2+sum(z) for z in itertools.combinations(e,r)]
    return np.sort(out)
def check(small=True):
    import scipy.sparse.linalg as sl
    for L,x in (((1,1),.2),((1,1),1.6),((2,1),.2),((2,1),1.7)):
        S=T(*L); a=np.linalg.eigvalsh(spinH(S,x).toarray()); b=levels(S,x); w=levels(S,x,-1)
        print('%dx%d x=%.1f: %d spin levels, %d sector levels, max difference %.1e; CONTROL opposite parity rule: %.2f'%(*L,x,len(a),len(b),abs(a-b).max(),abs(a-w).max()),flush=True)
    for x in (.2,1.7):
        # Lanczos does not find multiplicities, so distinct levels are compared
        S=T(3,1); a=np.sort(sl.eigsh(spinH(S,x),k=4,which='SA',return_eigenvectors=False,tol=1e-9)); D=lambda z:np.array(sorted(set(np.round(z,6)))); a=D(a); b=D(levels(S,x,1,3))[:len(a)]; w=D(levels(S,x,-1,3))[:len(a)]
        print('3x1 x=%.1f (18 spins): %d lowest distinct levels %s, max difference %.1e; CONTROL %.3f'%(x,len(a),a,abs(a-b).max(),abs(a-w).max()),flush=True)
def search(S,x,E0,budget,rng,pairs=49):
    """returns (E-E0,n,label) minimal over: one flipped triangle + 1 vortex (all positions), + 3 vortices (all triples if n<=16, else the 3 corners and random near ones),
    vortex pairs, two flipped triangles with 0 or 2 vortices at their corners, dense patterns, and annealing from the best and from random fields."""
    n=S.n; o=np.ones(2*n,int); best=(9e9,0,''); single=None; c=S.c
    def tr(chi,V,lab):
        nonlocal best
        v=np.ones(n,int); v[list(V)]=-1; r=(9e9,)
        for h in HOL:
            sb=S.gauge(chi,v,h); r=min(r,(S.low(x,chi,sb)-E0,S.ndef(chi,sb),lab,chi,v,h),key=lambda z:z[0])
        if r[0]<best[0]: best=r
        return r[0]
    f=o.copy(); f[0]=-1
    single=min(tr(f,(p,),'1 flipped + 1 vortex') for p in range(n))
    tr(f,(0,c(1,0),c(0,1)),'1 flipped + 3 vortices')
    if n<=16:
        for V in itertools.combinations(range(n),3): tr(f,V,'1 flipped + 3 vortices')
    if n<=pairs:
        for p in range(1,n): tr(o,(0,p),'2 vortices')
        for t in range(1,2*n) if n<=27 else (1,2,3): g=f.copy(); g[t]=-1; tr(g,(),'2 flipped'); K=set(S.tp.T.reshape(-1)[:0]); co=[p for p in range(n) if 0 in S.tp[p] or t in S.tp[p]]; [tr(g,V,'2 flipped + 2 vortices') for V in (itertools.combinations(co,2) if n<=16 else ())]
    alt=np.tile([1,-1],n)
    if n%2==0: tr(alt,(),'alternating')
    tr(alt,range(n),'alternating, all vortices') if (-1)**n==np.prod(alt) else None
    if n%2==0: tr(o,range(n),'all vortices')
    ann=9e9
    if budget:
        t0=time.time()
        for run in range(4):
            if run==0: chi,v,h=best[3].copy(),best[4].copy(),best[5]
            else:
                chi=rng.choice([1,-1],2*n) if run>1 else o.copy(); v=rng.choice([1,-1],n)
                if np.prod(v)!=np.prod(chi): v[0]*=-1
                h=HOL[rng.integers(4)]
            e=S.low(x,chi,S.gauge(chi,v,h)); m=budget//4
            for k in range(m):
                C,V,G=chi.copy(),v.copy(),h; z=rng.random()
                if z<.45: t=rng.integers(2*n); C[t]*=-1; V[rng.choice([p for p in range(n) if t in S.tp[p]])]*=-1
                elif z<.9: a=rng.integers(3*n); V[[p for p in range(n) if (S.star[p]==a).sum()%2]]*=-1
                else: G=HOL[rng.integers(4)]
                sb=S.gauge(C,V,G); nd=S.ndef(C,sb); y=S.low(x,C,sb)
                if y<e or rng.random()<np.exp(-(y-e)/(.3*(1-k/m)**2+1e-4)):
                    chi,v,h,e=C,V,G,y
                    if nd and y-E0<ann: ann=y-E0
                    if nd and y-E0<best[0]-1e-10: best=(y-E0,nd,'annealing',C.copy(),V.copy(),G)
    return single,best,ann
def run(cases):
    rng=np.random.default_rng(20261222)
    for (L1,L2),xs,budget in cases:
        S=T(L1,L2)
        for x in xs:
            t=time.time(); E0=vacuum(S,x); s,b,a=search(S,x,E0,budget,rng)
            print('RESULT %dx%d x=%.2f E0(vf)=%.5f | 1 flipped + 1 vortex: %+.5f | lowest found: %+.5f n=%d (%s) | annealing %s | %s (%.0f s)'%(L1,L2,x,E0,s,b[0],b[1],b[2],'%+.5f'%a if a<9e8 else '-','BELOW' if b[0]<-1e-9 else 'above',time.time()-t),flush=True)
if __name__=='__main__':
    m=sys.argv[1]
    if m=='check': check()
    if m=='table': run([((3,3),(.1,.2,.3,.5,1.,1.4,1.5,1.6,1.7),8000),((5,3),(.1,.2,.5,1.,1.5,1.6,1.7),4000),((5,5),(.1,.2,.5,1.,1.5,1.6,1.7),3000),((7,7),(.1,.2,1.5,1.6,1.7),0),((9,9),(1.6,1.7),0),((11,11),(1.7,),0)])
    if m=='even': run([((4,3),(.1,.2,.5,1.,1.5,1.6,1.7),3000),((4,4),(.1,.2,.5,1.,1.5,1.6,1.7),3000),((6,5),(.1,1.6,1.7),0),((6,6),(.1,1.6,1.7),0)])
    if m=='big':                                                                        # only the vortex positions near the flipped triangle (the minimum was there on all smaller tori)
        for L,x in ((9,1.7),(11,1.7),(13,1.7),(15,1.7)):
            S=T(L,L); c=S.c; f=np.ones(2*S.n,int); f[0]=-1; r=[]
            for p in ((0,0),(1,0),(1,1),(2,0)):
                v=np.ones(S.n,int); v[c(*p)]=-1; r.append(min(S.low(x,f,S.gauge(f,v,h)) for h in HOL))
            E0=vacuum(S,x); print('RESULT %dx%d x=%.2f | 1 flipped + 1 vortex at 4 positions near it: %s'%(L,L,x,' '.join('%+.5f'%(e-E0) for e in r)),flush=True)
    if m=='more':
        rng=np.random.default_rng(5)
        for L,x in (((9,9),.1),((9,9),.2),((9,3),.1),((9,3),.2),((9,3),.5),((9,3),1.),((9,3),1.5),((9,3),1.6),((9,3),1.7)):
            S=T(*L); o=np.ones(2*S.n,int); V=[(S.low(x,o,S.gauge(o,o[:S.n],h)),bool(S.physical(x,o,S.gauge(o,o[:S.n],h)))) for h in HOL]; E0=min(z[0] for z in V)
            s,b,a=search(S,x,E0,1500 if S.n<40 else 0,rng,81)
            print('RESULT %dx%d x=%.2f E0(vf)=%.5f sectors %s | 1 flipped + 1 vortex: %+.5f | lowest found: %+.5f n=%d (%s) | annealing %s | %s'%(*L,x,E0,[(round(float(z[0]),5),z[1]) for z in V],s,b[0],b[1],b[2],'%+.5f'%a if a<9e8 else '-','BELOW' if b[0]<-1e-9 else 'above'),flush=True)
    print('EXIT 0')
