# Second program for the flux threshold of ONE plaquette at U = 2, written from the statement: 1/g_*^2 = sup 2 h(alpha)/alpha^2.
# Gauge: phase alpha/4 on every bond, so the total momentum is conserved. Basis: occupation of the momenta 0, pi/2, pi, 3pi/2.
# There k_N(alpha) = diag( -2 sum cos(p + alpha/4) ) + (U/4) * (integer matrix) + const is REAL, with blocks of at most 10 x 10.
# A block has all eigenvalues > -c alpha^2 if the interval LDL^T factorisation of k + c alpha^2 has only positive pivots (arb).
# Output: a proved lower and upper bound of g_*^2; flux up to pi (G is even and has period 2 pi, and alpha^2 grows).
import sys,math,resource,itertools
from flint import arb,arb_mat,ctx
ctx.prec=80
U=arb(2); pop=lambda x:bin(x).count('1')
def sec(u,d):
    A=[m for m in range(16) if pop(m)==u]; B=[m for m in range(16) if pop(m)==d]; o={}
    for a in A:
        for b in B: o.setdefault((sum(p for p in range(4) if a>>p&1)+sum(p for p in range(4) if b>>p&1))%4,[]).append((a,b))
    return o
def hop(m,p,r):                                                # a*_r a_p on a configuration of one spin
    if not m>>p&1: return None
    s=(-1)**pop(m&((1<<p)-1)); m^=1<<p
    if m>>r&1: return None
    return m|1<<r, s*(-1)**pop(m&((1<<r)-1))
def inter(B):
    ix={x:i for i,x in enumerate(B)}; M=[[0]*len(B) for _ in B]
    for j,(a,b) in enumerate(B):
        for q in range(4):
            for p in range(4):
                x=hop(a,p,(p+q)%4)
                if x is None: continue
                for r in range(4):
                    y=hop(b,r,(r-q)%4)
                    if y: M[ix[x[0],y[0]]][j]+=x[1]*y[1]
    return M
blocks={}
for N in range(0,5):
    u,d=(N+1)//2,N//2; blocks[N]=[(B,inter(B)) for B in sec(u,d).values()]
def mat(N,B,M,al,shift):
    c=[(arb.pi()*p/2+al/4).cos()*(-2) for p in range(4)]; m=len(B); K=[[U*M[i][j]/4 for j in range(m)] for i in range(m)]
    for i,(a,b) in enumerate(B): K[i][i]+=sum((c[p] for p in range(4) if a>>p&1),arb(0))+sum((c[p] for p in range(4) if b>>p&1),arb(0))-U*N/2+U+shift
    return K
def pos(K):
    K=[r[:] for r in K]; m=len(K)
    for i in range(m):
        if not K[i][i]>0: return False
        for j in range(i+1,m):
            f=K[j][i]/K[i][i]
            for l in range(i+1,m): K[j][l]=K[j][l]-f*K[i][l]
    return True
def level(N):                                                  # enclosure of the lowest level at flux 0 by bisection with pos()
    lo,hi=-20.,20.
    for _ in range(60):
        x=(lo+hi)/2
        if all(pos(mat(N,B,M,arb(0),arb(-x))) for B,M in blocks[N]): lo=x
        else: hi=x
    # upper bound: Rayleigh quotient of a floating vector
    import numpy as np; best=1e9
    for B,M in blocks[N]:
        K=mat(N,B,M,arb(0),arb(0)); F=np.array([[float(x.mid()) for x in r] for r in K]); w,V=np.linalg.eigh((F+F.T)/2); v=[arb(float(x)) for x in V[:,0]]
        r=sum((v[i]*K[i][j]*v[j] for i in range(len(v)) for j in range(len(v))),arb(0))/sum((x*x for x in v),arb(0)); best=min(best,float(r.upper()))
    return arb((lo+best)/2,(best-lo)/2+1e-13)
E4,E2=level(4),level(2); nu=(E2-E4)/2; sh=lambda N:nu*(N-4)-E4
ball=lambda a,b:arb((a+b)/2,(b-a)/2*(1+1e-12))
def ok(N,a,b,c):                                               # all eigenvalues of k_N(alpha) + c alpha^2 positive for alpha in [a,b]
    al=ball(a,b); s=sh(N)+arb(c)*al*al
    return all(pos(mat(N,B,M,al,s)) for B,M in blocks[N])
def cover(N,a,b,c,depth=0):
    if ok(N,a,b,c): return 1
    if depth>26: print(f'not proved: N={N}, flux near {a:.4f}'); raise SystemExit(0 if sys.argv[2:]==['control'] else 1)
    m=(a+b)/2; return cover(N,a,m,c,depth+1)+cover(N,m,b,c,depth+1)
def small(N,a1,c):
    """alpha in [0,a1], N = 2 or 4, where the level at 0 is 0: k(alpha) = k + 2 sin(alpha/4) S + 2(1-cos(alpha/4)) C, S = sum sin p, C = sum cos p.
    The ground state f at 0 has the total momentum 0 and is real in the sites, so <f,S f> = 0; |S|,|C| <= 2; S and C conserve it, so only the second level lo of the same block enters; the other blocks start at their own level."""
    import numpy as np
    def count(x,bl):                                           # number of levels below x in the given blocks (signs of the pivots), None if undecided
        neg=0
        for B,M in bl:
            K=mat(N,B,M,arb(0),sh(N)-x); m=len(K)
            for i in range(m):
                if K[i][i]<0: neg+=1
                elif not K[i][i]>0: return None
                for j in range(i+1,m):
                    f=K[j][i]/K[i][i]
                    for l in range(i+1,m): K[j][l]=K[j][l]-f*K[i][l]
        return neg
    def second(bl):
        lo,hi=0.,8.
        for _ in range(40):
            x=(lo+hi)/2
            if count(x,bl)==1: lo=x
            else: hi=x
        return lo
    allb=second(blocks[N]); own=[bm for bm in blocks[N] if count(1e-3,[bm])==1]; assert len(own)==1; lo=second(own)
    # unit vector cos(b) f + sin(b) g: <k(alpha)> >= -|<f,V f>| - ||V f||^2/(lo - |V|), V = 2 sin(alpha/4) S + 2(1-cos(alpha/4)) C
    best=(1e9,)
    for B,M in blocks[N]:
        K=mat(N,B,M,arb(0),arb(0)); F=np.array([[float(x.mid()) for x in r] for r in K]); w,V=np.linalg.eigh((F+F.T)/2)
        if w[0]<best[0]: best=(w[0],V[:,0],B)
    sn=(0,1,0,-1); nS=float(np.sqrt(sum((best[1][i]*sum(sn[p]*((a_>>p&1)+(b_>>p&1)) for p in range(4)))**2 for i,(a_,b_) in enumerate(best[2])))) + 1e-9
    s=a1/4; e=a1*a1/16; nV=4*s+2*e
    need=(2*e+(2*s*nS+2*e)**2/(lo-nV))/a1**2
    assert allb>nV                                             # the other blocks stay positive
    return allb,lo,need
if __name__=='__main__':
    c_hi=float(eval(sys.argv[1],{})) if len(sys.argv)>1 else 1/(2*.17164)      # claim: k_N(alpha) >= - c alpha^2, c = 1/(2 g^2)
    print('E4,E2,nu:',E4.str(12),E2.str(12),nu.str(10)); a1=.02
    good=True
    for N in (2,4):
        l2,lo,need=small(N,a1,c_hi); print(f'N={N}: second level {l2:.5f}, in the block of the ground state {lo:.5f}; for alpha <= {a1}: -level <= {need:.4f} alpha^2, allowed {c_hi:.4f}', 'ok' if need<c_hi else 'NOT PROVED'); good&=need<c_hi
    for N in (0,1,2,3,4):                                      # N > 4: particle-hole image, k_(8-N) + 2 nu (4-N') larger
        n=cover(N,a1 if N in(2,4) else 0.,math.pi+1e-9,c_hi); print(f'N={N}: positive on [{a1 if N in (2,4) else 0},pi], {n} intervals')
    print(f'PROVED: g_*^2 >= {1/(2*c_hi):.5f}' if good else 'NOT PROVED')
    import numpy as np; best=None                              # upper bound of g_*^2: Rayleigh quotients with 3 electrons
    for i in range(41):
        al=.06+.001*i; A=arb(al)
        for B,M in blocks[3]:
            K=mat(3,B,M,A,sh(3)); F=np.array([[float(x.mid()) for x in r] for r in K]); w,V=np.linalg.eigh((F+F.T)/2); v=[arb(float(x)) for x in V[:,0]]
            r=sum((v[i]*K[i][j]*v[j] for i in range(len(v)) for j in range(len(v))),arb(0))/sum((x*x for x in v),arb(0)); g=-2*float(r.upper())/al**2
            if best is None or g>best[0]: best=(g,al)
    print(f'PROVED: g_*^2 <= {1/best[0]*(1+1e-9):.6f} (3 electrons, alpha = {best[1]:.3f})')
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1<<20)))
