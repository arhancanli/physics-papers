"""Program A: the whole criterion r < 1 of the paper for the cases of Table 1, and controls that must fail.
 H = sum_<xy> [ -(XX'+YY') + ZZ' ] + sum_x P(Z_x),   P(n) = -A n^2 + B n^4 - min,   spin S, lattice Z^d.
 * star bounds Lambda(P;J,K): a positive rational vector and the inequality (h u)_k >= lam u_k in exact integers,
   in the space of centre x occupation numbers of the leaves (unnormalised basis, so that all entries are rational);
 * product energy: exact fractions, square roots rounded down;
 * integrals: upper Riemann sums over cubes in momentum space, cosines rounded up with Arb, double precision for the sum,
   with a factor 1+1e-7 that covers every rounding error (fewer than 1e8 nonnegative terms, each with relative error below 1e-10);
 * r: Arb, upper end of the ball.                                          usage: criterion_exact.py [case ...]"""
import sys, numpy as np
from fractions import Fraction as F
from math import isqrt, inf, nextafter, ceil, floor
from flint import arb, ctx
ctx.prec = 100
ru=lambda x,k=4: ceil(F(x)*10**k)/10**k           # printed upper bounds are rounded up,
rd=lambda x,k=4: floor(F(x)*10**k)/10**k          # printed lower bounds down
CASES = {                      # S, d, A, B, integer product vector for n = S, S-1, ..., -S, temperature
 'S52': (F(5,2),3,F(13),F(15,8),(5521,7644,3134,1059,365,64),F(1,20)),
 'S3' : (F(3),3,F(10),F(1),(5188,7608,3671,1248,394,112,17),F(1,5)),
 'S4' : (F(4),2,F(9,2),F(11,40),(3734,7059,5335,2578,997,345,108,27,4),None),
 'S92': (F(9,2),2,F(9,2),F(1,5),(4130,7078,5137,2376,855,268,77,20,4,1),None)}
CONTROLS = [(F(5,2),3,F(a),F(b)) for a,b in ((0,0),(1,0),(-1,0),(12,2),(13,F(3,2)))]
FC, FA, FAM, FS, FW = F(1,2), F(1,2), F(3,10), F(1,5), F(1,10)          # the numbers f in Section 7.1

def potential(S,A,B):
    q=int(2*S+1); n=[-S+i for i in range(q)]; P=[-A*x*x+B*x**4 for x in n]; m=min(P); P=[p-m for p in P]
    b=[int(S*(S+1)-n[i]*(n[i]+1)) for i in range(q-1)]                   # b[i] = |<n_i+1|S^+|n_i>|^2
    W=[F(1,2)*((b[i]*(P[i+1]-P[i]) if i<q-1 else 0)+(b[i-1]*(P[i-1]-P[i]) if i else 0)) for i in range(q)]
    return q,n,b,P,W

def occupations(r,k):
    if k==1: yield (r,); return
    for t in range(r+1):
        for c in occupations(r-t,k-1): yield (t,)+c

class Star:
    """h = Q(Z0)/2 + (1/4d) sum_leaves Q + (1/2) sum_leaves [ -J(XX'+YY') + K ZZ' ] on monomials e_i * prod_l e_l^(o_l)."""
    def __init__(s,q,n,b,d):
        s.z=2*d; s.q=q; s.n=n; s.keys=[(i,o) for i in range(q) for o in occupations(s.z,q)]; idx={k:t for t,k in enumerate(s.keys)}
        s.rows=[[] for _ in s.keys]
        for (i,o),k in idx.items():
            for l in range(1,q):
                if o[l] and i+1<q:   p=list(o);p[l]-=1;p[l-1]+=1; s.rows[idx[(i+1,tuple(p))]].append((k,o[l]*b[l-1]))    # S+_0 S-_leaf
                if o[l-1] and i>0:   p=list(o);p[l-1]-=1;p[l]+=1; s.rows[idx[(i-1,tuple(p))]].append((k,o[l-1]*b[i-1])) # S-_0 S+_leaf
        s.R=np.array([r for r,row in enumerate(s.rows) for _ in row]); s.C=np.array([c for row in s.rows for c,_ in row]); s.V=np.array([v for row in s.rows for _,v in row],float)
        s.sec=np.array([i+sum(l*o[l] for l in range(q)) for i,o in s.keys]); s.leafz=[sum(o[l]*n[l] for l in range(q)) for i,o in s.keys]
    def diagonal(s,Q,K): return [Q[i]/2+sum(o[l]*Q[l] for l in range(s.q))/(2*s.z)+K*s.n[i]*lz/2 for (i,o),lz in zip(s.keys,s.leafz)]
    def vector(s,D,J,iters=2500):                                        # floating-point search for a good positive vector
        N=len(D); Df=np.array([float(x) for x in D]); c=Df.max()+1; g=float(J)/4; u=np.ones(N); T=lambda u: np.bincount(s.R,weights=s.V*u[s.C],minlength=N)
        for _ in range(iters):
            u=(c-Df)*u+g*T(u); m=np.zeros(s.sec.max()+1); np.maximum.at(m,s.sec,u); u/=m[s.sec]
        return u,(Df-g*T(u)/u).min()
    def check(s,D,J,u,lam):                                              # exact: (h u)_k >= lam u_k for all k, u > 0
        U=[int(F(float(x))*2**1074) for x in u]                          # a double is an integer multiple of 2^-1074
        return all(x>0 for x in U) and all((D[k]-lam)*4*U[k]>=J*sum(v*U[c] for c,v in s.rows[k]) for k in range(len(D)))
    def bound(s,Q,J,K):
        D=s.diagonal(Q,K); u,m=s.vector(D,J); lam=F(int(np.floor(m*10**6))-1,10**6)
        if not s.check(D,J,u,lam): raise SystemExit('REFUSED: vector does not certify '+str(lam))
        return lam

def down(x): k=10**15; return F(isqrt(int(x*k*k)),k)
def product_energy(q,n,b,P,d,v):                                         # v listed from n=S down to n=-S; exact upper bound
    p=[F(x) for x in v][::-1]; N=sum(x*x for x in p); x=sum(p[i]*p[i+1]*down(F(b[i])) for i in range(q-1))/N
    m=sum(n[i]*p[i]**2 for i in range(q))/N; e=sum(P[i]*p[i]**2 for i in range(q))/N-d*(x*x+m*m); return F(int(np.ceil(e*10**5)),10**5)
def search_product(S,q,n,b,P,d):                                         # used for the controls only
    X=np.diag([.5*x**.5 for x in b],1); X=X+X.T; nf=np.array([float(x) for x in n]); Pf=np.array([float(x) for x in P]); best=(inf,)
    for a0 in (.3,.9):
        for m0 in (.2,.5,.8):
            a,m=a0*float(S),m0*float(S)
            for _ in range(5000): w,V=np.linalg.eigh(np.diag(Pf-2*d*m*nf)-2*d*a*X); p=abs(V[:,0]); a,m=p@X@p,(nf*p*p).sum()
            best=min(best,((Pf*p*p).sum()-d*(a*a+m*m),tuple(p)))
    return [int(round(x*10**6)) for x in best[1]][::-1]

def up(x): return nextafter(float(x.upper()) if isinstance(x,arb) else float(x),inf)
def riemann(f,d,N):
    """upper bound for the mean over the torus of f(gamma)1{gamma>0}, f increasing; the cube at the origin is left out."""
    c=np.array([1.0 if i==0 else up((arb.pi()*i/N).cos()) for i in range(N)]); tot=0.
    def part(g): g=np.minimum(g+2e-15,1.); return float(f(g[g>0]).sum())
    if d==3:
        for i in range(N):
            g=(c[i]+c[:,None]+c[None,:])/3
            if i==0: g[0,0]=-1
            tot+=part(g)
    else: g=(c[:,None]+c[None,:])/2; g[0,0]=-1; tot=part(g)
    return arb(tot)*(1+arb(10)**-7)/N**d
def corner(d,N,power):                                                   # mean of (1-gamma)^(-power/2) over the cube [0,pi/N]^d, from 1-cos p >= 2p^2/pi^2
    h=arb.pi()/N; pi=arb.pi(); c=(pi*pi*d/2)
    if power==1: return c.sqrt()*((pi/2)*(3*h*h/2) if d==3 else (pi/2)*arb(2).sqrt()*h)/pi**d
    return c*(pi/2)*(arb(3).sqrt()*h)/pi**3
def q_(x): x=F(x); return arb(x.numerator)/x.denominator

def criterion(S,d,A,B,v,temps,N,say=print):
    q,n,b,P,W=potential(S,A,B); st=Star(q,n,b,d); e0=product_energy(q,n,b,P,d,v or search_product(S,q,n,b,P,d)); one=F(1)
    L=dict(c=st.bound(P,one,1-FC),a=st.bound(P,1-FA,one),A=st.bound(P,1+FAM,one),s=st.bound(P,1+FS,1+2*FS),W=st.bound([p-FW*w for p,w in zip(P,W)],one,one))
    say('  star bounds',{k:str(x) for k,x in L.items()},'product energy',e0); I1=None; res=[]
    for T in temps:
        e=q_(e0)+q_(T)*arb(q).log(); cmin=(q_(L['c'])-e)/(d*q_(FC)); amin=(q_(L['a'])-e)/(d*q_(FA)); amax=(e-q_(L['A']))/(d*q_(FAM)); s=(e-q_(L['s']))/(d*q_(FS)); w=(e-q_(L['W']))/q_(FW)
        say('  T=%s: c_min %.5f a_min %.5f a_max %.5f (a+2c)_max %.5f W_max %.5f'%(T,rd(-up(-cmin),5),rd(-up(-amin),5),ru(up(amax),5),ru(up(s),5),ru(up(w),5)))
        if not (cmin>0 and amin>0): say('  c_min or a_min is not positive'); res.append(None); continue
        if I1 is None: I1=riemann(lambda g:g*np.sqrt((1+g)/(1-g)),d,N)+corner(d,N,1)*arb(2).sqrt()
        wu,su=up(w),up(s); I2=riemann(lambda g:g*np.sqrt((wu+d*(1+g)*su)/(8*d*(1-g))),d,N)+corner(d,N,1)*((arb(wu)+2*d*arb(su))/(8*d)).sqrt(); th=arb(0)
        if T: th=q_(T)/(2*d)*(riemann(lambda g:g/(1-g),3,N)+corner(3,N,2))
        Iz=amax.sqrt()*I1/2+th; Ix=I2+th; r=Iz/cmin+2*Ix/amin
        say('  I_z <= %.4f  2 I_x <= %.4f  r_z <= %.4f  r_x <= %.4f  r <= %.4f   orders >= %.4f, %.4f'%(ru(up(Iz)),ru(up(2*Ix)),ru(up(Iz/cmin)),ru(up(2*Ix/amin)),ru(up(r)),rd(-up(Iz-cmin)),rd(-up(2*Ix-amin)))); res.append(up(r))
    return res

if __name__=='__main__':
    ok=True
    for name in (sys.argv[1:] or list(CASES)):
        S,d,A,B,v,T=CASES[name]; print('case S=%s d=%d A=%s B=%s'%(S,d,A,B)); r=criterion(S,d,A,B,v,[F(0)]+([T] if T else []),360 if d==3 else 4000); good=all(x is not None and x<1 for x in r); ok&=good
        print('  PASS' if good else '  FAIL')
    if not sys.argv[1:]:
        for S,d,A,B in CONTROLS:
            print('control S=%s d=%d A=%s B=%s'%(S,d,A,B)); r=criterion(S,d,A,B,None,[F(0)],120)[0]; bad=r is None or r>=1; ok&=bad; print('  refused, as it must be' if bad else '  ACCEPTED: PROGRAM IS WRONG')
        S,d,A,B,v,T=CASES['S52']; q,n,b,P,W=potential(S,A,B); st=Star(q,n,b,d); D=st.diagonal(P,F(1,2)); u,m=st.vector(D,F(1)); lam=F(int(np.floor(m*10**6))-1,10**6); w=u.copy(); w[1000]*=.99; z=u.copy(); z[1000]=-z[1000]
        t=[st.check(D,F(1),u,lam),st.check(D,F(1),w,lam),st.check(D,F(1),z,lam),st.check(D,F(1),u,lam+F(1,10**5))]; ok&=t==[True,False,False,False]
        print('control: right vector %s, one entry changed by 1%% %s, one entry negative %s, bound raised by 1e-5 %s'%tuple('accepted' if x else 'refused' for x in t))
    print('RESULT criterion_exact:','VERIFIED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
