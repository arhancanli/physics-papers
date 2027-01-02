# Second program for the cell of two plaquettes (and for one plaquette), written from the statement of the theorem.
# Method: the sites of the cell are the points of Z2^3 (one plaquette: Z2^2), the hopping joins j and j+e. The mirrors through the
# middle of bonds and the exchange of the rings are the translations j -> j+d. In the basis a_q = 8^(-1/2) sum_j (-1)^(q.j) a_j the
# hopping is diagonal and the repulsion is (U/8) times an INTEGER matrix, so all matrix entries are exact; total q is conserved.
# Every block is diagonalised in floating point and the result is enclosed with ball arithmetic (python-flint, arb).
# Usage: python -I -B cell2.py cell | ring | control
import sys,math,itertools,resource,numpy as np
from flint import arb,arb_mat,ctx
ctx.prec=80
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1<<20 if sys.platform=='darwin' else 1<<10)
    if m>280: print('STOP: memory',m); sys.exit(3)
    return m
pop=lambda x:bin(x).count('1')
class Cell:
    def __init__(s,nb,U,t,box):
        s.nb=nb; s.n=1<<nb; s.U=U; s.t=t; s.box=box            # t = hopping of every direction, box = radius for U and t[2]
        s.st=[[m for m in range(1<<s.n) if pop(m)==k] for k in range(s.n+1)]
        s.ix=[{m:i for i,m in enumerate(l)} for l in s.st]
        def q(m):
            r=0
            for j in range(s.n):
                if m>>j&1: r^=j
            return r
        s.mom=[np.array([q(m) for m in l]) for l in s.st]; s.rho=[s.mkrho(k) for k in range(s.n+1)]
    def mkrho(s,k):                                            # sum over q of a*_{p+q} a_p, all q in one integer matrix (q = difference of momenta)
        R=np.zeros((len(s.st[k]),)*2,dtype=np.int64)
        for c,m in enumerate(s.st[k]):
            for p in range(s.n):
                if m>>p&1:
                    for q in range(s.n):
                        r=p^q; m1=m^(1<<p)
                        if m1>>r&1: continue
                        sg=(-1)**(pop(m&((1<<p)-1))+pop(m1&((1<<r)-1))); R[s.ix[k][m1|1<<r],c]+=sg
        return R
    def basis(s,u,d,Q): 
        A=s.mom[u][:,None]^s.mom[d][None,:]; return np.nonzero(A==Q)
    def kin(s,k):                                              # integer coefficients of every hopping t[i] for each configuration
        return np.array([[sum(-(1-2*(j>>i&1)) for j in range(s.n) if m>>j&1) for m in s.st[k]] for i in range(s.nb)])
    def ints(s,u,d,Q):
        a,b=s.basis(u,d,Q); M=s.rho[u][np.ix_(a,a)]*s.rho[d][np.ix_(b,b)]
        # the same transfer q must be taken by both spins: conservation of total q does this
        return a,b,M,s.kin(u)[:,a]+s.kin(d)[:,b]
    def block(s,u,d,Q):
        """floating eigen-decomposition and a proved bound eps for || K - V L V^T || with an orthogonal V (centre of the box)"""
        a,b,M,T=s.ints(u,d,Q); N=u+d; n=s.n
        D=sum(s.t[i]*T[i] for i in range(s.nb))-s.U*N/2+s.U*n/4
        K=M*(s.U/n)+np.diag(D); L,V=np.linalg.eigh(K); m=len(L)
        Ua=arb(s.Us); ta=[arb(x) for x in s.ts]
        KA=arb_mat(m,m,M.ravel().tolist())*(Ua/n)
        for i in range(m): KA[i,i]+=sum(ta[j]*int(T[j][i]) for j in range(s.nb))-Ua*N/2+Ua*n/4
        VA=arb_mat(m,m,V.ravel().tolist()); VT=VA.transpose(); r2=al2=arb(0)
        for c0 in range(0,m,48):                               # in strips of 48 columns: memory
            c=min(48,m-c0); W=arb_mat(m,c,V[:,c0:c0+c].ravel().tolist()); R=KA*W; R=R-arb_mat(m,c,[x for i in range(m) for x in [arb(float(V[i,c0+j]))*arb(float(L[c0+j])) for j in range(c)]])
            G=VT*W
            for j in range(c): G[c0+j,j]-=1
            r2+=sum((x*x for x in R.entries()),arb(0)); al2+=sum((x*x for x in G.entries()),arb(0))
        fro=lambda x:float(x.sqrt().upper())*(1+1e-12); R,G=r2,al2; del VA,VT,KA
        r,al=fro(R),fro(G); assert al<1e-6
        nk=2*max(abs(L[0]),abs(L[-1]))+1; mem()
        return a,b,L,V,r+2*nk*al,al
    def amat(s,k):                                             # a_q from k to k-1 particles of one spin: dictionary q -> (row, sign) arrays
        o=[]
        for q in range(s.n):
            r=np.full(len(s.st[k]),-1); g=np.zeros(len(s.st[k]))
            for c,m in enumerate(s.st[k]):
                if m>>q&1: r[c]=s.ix[k-1][m^(1<<q)]; g[c]=(-1)**pop(m&((1<<q)-1))
            o.append((r,g))
        return o
def run(nb,Us,ts,box,bad=False):
    c=Cell(nb,float(eval(Us)),[float(eval(x)) for x in ts],box); c.Us=arb(eval(Us.split('/')[0]))/(eval(Us.split('/')[1]) if '/' in Us else 1)
    c.ts=[arb(eval(x.split('/')[0]))/(eval(x.split('/')[1]) if '/' in x else 1) for x in ts]; n=c.n
    # box: |dU| <= box: operator norm of sum (n-1/2)(n-1/2) is n/4; |d t2| <= box: the norm of the hopping in one direction is n
    dv=box*(n/4+n)
    lev={}; keep={}; H=n//2*2                                  # H = number of electrons of f_+ (half filling)
    for N in range(0,n+1):
        u,d=(N+1)//2,N//2
        for Q in range(n):
            if len(c.basis(u,d,Q)[0])==0: continue
            a,b,L,V,e,al=c.block(u,d,Q); lev[N,Q]=(L,e)
            keep[N,Q]=(a,b,L,V if N in(H-1,H-3) else V[:,:1].copy())if N in(H,H-1,H-2,H-3)else None
    low=lambda N:sorted((x,Q) for Q in range(n) if (N,Q) in lev for x in lev[N,Q][0][:3])
    eps=max(e for L,e in lev.values()); d0=eps+dv
    (Ep,Qp),(Ep2,_)=low(H)[:2]; (Em,Qm),(Em2,_)=low(H-2)[:2]; nu=(Em-Ep)/2
    # k_N = H_N + nu (N-n) - Ep ; true nu and E differ by at most d0 each; N > n is the particle-hole image, k_N = H_(2n-N) + nu (N-n) - Ep
    K=lambda N:(lambda M:low(M)[0][0]+nu*(N-n)-Ep)(min(N,2*n-N)); err=lambda N:d0*(1+1+abs(N-n))
    g={N:K(N)-err(N) for N in range(2*n+1) if N not in(H,H-2)}; gp=Ep2-Ep-2*d0; gm=Em2-Em-2*d0
    gap=min(min(g.values()),gp,gm)
    print(f'U={Us} t={ts} box={box:g}: nu={nu:.7f}, largest proved defect {eps:.1e}, gap >= {gap:.6f}; second level with N={H}: {gp:.5f}, N={H-2}: {gm:.5f}; N={H-1}: {g[H-1]:.5f}, N={H-3}: {g[H-3]:.5f}, N={H+1}: {g[H+1]:.5f}')
    print(f'  total q of f_+ and f_-: {Qp}, {Qm}; equal: {Qp==Qm} (then every mirror through bonds and the exchange has r_+ r_- = +1)')
    if gap<=0: print('  gap not positive: (C1) fails'); return gap,float('inf')
    # vectors
    fp=keep[H,Qp][3][:,0]; fm=keep[H-2,Qm][3][:,0]
    h=H//2; am={k:c.amat(k) for k in (h-1,h)}
    def app(f,key,q,cr):                                       # a_q (spin up) or a*_q (spin up) on f; result in the block with the new q
        N,Q=key; a,b,_,_=keep[key]; u=(N+1)//2; Q2=Q^q
        ku=u+1 if cr else u; r,sg=am[ku][q] if ku in am else c.amat(ku)[q]
        nu_,nd=(u+1,N//2) if cr else (u-1,N//2)
        # blocks are stored with up >= down; here up = nu_, down = nd: build the block directly if it is not stored in this order
        return nu_,nd,Q2,r,sg,a,b
    cache={}
    def blk(u,d,Q):
        if (u,d,Q) not in cache:
            if (u+d,Q) in lev and ((u+d+1)//2,(u+d)//2)==(u,d) and keep.get((u+d,Q)): cache[u,d,Q]=keep[u+d,Q]
            else: a,b,L,V,e,al=c.block(u,d,Q); cache[u,d,Q]=(a,b,L,V)
        return cache[u,d,Q]
    def coef(f,key,q,cr):
        u,d,Q,r,sg,a,b=app(f,key,q,cr); A,B,L,V=blk(u,d,Q); pos=-np.ones((len(c.st[u]),len(c.st[d])),dtype=int); pos[A,B]=np.arange(len(A))
        v=np.zeros(len(A))
        if cr:                                                 # a*_q is the transpose of a_q
            for x in range(len(r)):
                if r[x]>=0:
                    w=np.nonzero(a==r[x])[0]; v[pos[x,b[w]]]+=sg[x]*f[w]
        else:
            ok=r[a]>=0; np.add.at(v,pos[r[a[ok]],b[ok]],sg[a[ok]]*f[ok])
        return V.T@v,L,(u+d)
    # rho: f_- | a_(q,dn) e^{-uk} a_(q,up) | f_+ : a*_(q,dn) f_- lives with h up... use singlets: a*_(q,dn) f_- = spin flip of a*_(q,up) f_-
    J=JD=C1=0.; sh=lambda N:nu*(N-n)-Ep
    for q in range(n):
        be,L,N=coef(fp,(H,Qp),q,False)                         # a_up f_+ : (h-1,h)
        # a*_(q,up) f_- in (h,h-1); exchange of the spins maps it to (h-1,h) up to one sign for the block
        u,d=h-1,h; A,B,L0,V=blk(u,d,Qp^q); pos=-np.ones((len(c.st[u]),len(c.st[d])),dtype=int); pos[A,B]=np.arange(len(A))
        a,b,_,_=keep[H-2,Qm]; v=np.zeros(len(A)); r,sg=am[h][q]
        for x in range(len(r)):                                # a*_(q,dn): acts on the second factor, parity of the first factor is a common sign
            if r[x]>=0:
                w=np.nonzero(b==r[x])[0]
                if Qp==Qm: v[pos[a[w],x]]+=sg[x]*fm[w]
        al=V.T@v; y=al*be; E=L+sh(N); J+=2*2*float(y@(y/(E[:,None]+E[None,:])).T.sum(axis=1)) if False else 2*2*float(np.sum(y[:,None]*y[None,:]/(E[:,None]+E[None,:])))
        # xi, xi'
        def W(x,Ex,z,Ez): return float(np.sum(x[:,None]*z[None,:]/(Ex[:,None]+Ez[None,:])))
        t=[]
        for cr in (False,True):
            x,Lx,Nx=coef(fp,(H,Qp),q,cr); z,Lz,Nz=coef(fm,(H-2,Qm),q,cr); Ex=Lx+sh(Nx); Ez=Lz+sh(Nz); x=x*x; z=z*z
            t.append((W(x,Ex,x,Ex)-2*W(x,Ex,z,Ez)+W(z,Ez,z,Ez))/4); C1+=W(x,Ex,x,Ex)-W(z,Ez,z,Ez)
        JD+=4*2*sum(t); mem()
    # error bounds (Cauchy-Schwarz in L^2(du), see the paper)
    dfp=math.sqrt(2)*d0/(Ep2-Ep-2*d0); dfm=math.sqrt(2)*d0/(Em2-Em-2*d0)
    g7,g5,g9=g[H-1],g[H-3],g[H+1]; dk=lambda N:err(N)+eps
    nr=math.sqrt(J/2); er=(math.sqrt(2*n-H+2)*dfm+math.sqrt(H)*dfp)/math.sqrt(2*g7)+dk(H-1)*math.sqrt(H)/(2*g7**1.5)+1e-6
    eJ=2*(2*nr*er+er*er)
    nx=math.sqrt(JD/4); tm=lambda M,df,gg,dd:2*math.sqrt(M)*df/math.sqrt(2*gg)+dd*math.sqrt(M)/(2*gg**1.5)
    ex=.5*(tm(H,dfp,g7,dk(H-1))+tm(H-2,dfm,g5,dk(H-3))+tm(2*n-H,dfp,g9,dk(H+1))+tm(2*n-H+2,dfm,g7,dk(H-1)))+1e-6
    eD=4*(2*nx*ex+ex*ex)
    print(f'  J_0 = {J:.5f} +- {eJ:.2g}, J_0 Delta = {JD:.5f} +- {eD:.2g}: Delta = {JD/J:.6f}, proved Delta <= {(JD+eD)/(J-eJ):.5f}')
    print(f'  c_1 = {C1:.3f} (floating point): best detuning mu = 3 c_1 lambda^2')
    print(f'  peak MB {mem():.0f}'); return gap,(JD+eD)/(J-eJ)
if __name__=='__main__':
    w=sys.argv[1]
    if w=='ring': run(2,'2',['1','1'],0.); run(2,'2',['1','1'],1e-7)
    if w=='cell': run(3,'2',['1','1','1/100'],1e-7)
    if w=='control':                                           # must NOT pass: t2 too large (levels in the wrong order or Delta >= 1), and weak binding lost
        for U,t2 in (('2','1/20'),('6','1/100')):
            g_,D=run(3,U,['1','1',t2],0.); print('  CONTROL',U,t2,'refused' if not(g_>0 and D<1) else 'PASSED: BAD')
