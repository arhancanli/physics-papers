# nodes.py : checks for the d-wave state with node lines, section "The state with node lines". Floating point, tests of the algebra, not part of the proof.
# (1) the grid: largest value mu of sum <eta_ab, Pi_ab eta_ab> / sum |eta_ab|^2 over eta_ab = x_a + y_b, and the formulas of the proof of the grid lemma on the best vector;
# (2) the exact relations, the bound (few) and the order estimate in the full space of 8 and 9 sites; (3) the product formula at half filling.
import numpy as np, scipy.sparse as sp, resource, itertools
from scipy.sparse.linalg import LinearOperator, eigsh
def grid(A,B,empty=(),spin=True):
    n=A*B+1; x=np.arange(1<<n,dtype=np.int64); pc=np.zeros(1<<n,np.int8)
    for j in range(n): pc+=((x>>j)&1).astype(np.int8)
    s=x[pc==n//2]; D=len(s); rows=np.array([np.r_[np.eye(A)[a],np.eye(B)[b]] for a in range(A) for b in range(B)]); u,sv,_=np.linalg.svd(rows,full_matrices=False); J=u[:,sv>1e-9]; m=J.shape[1]
    sw=lambda i,k:np.searchsorted(s,s^((((s>>i)^(s>>k))&1)*((1<<i)|(1<<k)))); ix=[sw(0,1+i) for i in range(A*B)]
    def mv(v):
        v=v.reshape(m,D); y=np.zeros_like(v)
        for i in range(A*B):
            if i not in empty: z=J[i]@v; y+=np.outer(J[i],(z-z[ix[i]])/2 if spin else z)
        return y.ravel()
    v0=np.random.default_rng(1).normal(size=m*D); w,v=eigsh(LinearOperator((m*D,)*2,matvec=mv,dtype=float),k=1,which='LA',ncv=14,tol=1e-9,v0=v0); return w[0],(J@v[:,0].reshape(m,D)).reshape(A,B,D),sw
def steps(M):                                     # eta_ab = r_a + d_b, singlets up to the accuracy of the eigenvector; Q_z(v) = <v,(Pi_z - 1/4) v>
    val,e,sw=grid(M,M); e=e*M/np.sqrt((e**2).sum()); q=lambda a,b:1+a*M+b; n2=lambda x:float((x**2).sum()); O=lambda z,x:(x-x[sw(0,z)])/2-x/4
    r=e.mean(1); m=e.mean((0,1)); d=e.mean(0)-m; I=list(itertools.product(range(M),repeat=2)); far=max(abs(e[x]@O(q(*z),e[x])) for x in I for z in I if x!=z); own=max(abs(e[z]@O(q(*z),e[z])-.75*n2(e[z])) for z in I)
    lhs=[M*(r[a]@O(q(a,b),r[a])+d[b]@O(q(a,b),d[b])) for a,b in I]; rhs=[.75*(2-1/M)*n2(e[a,b])-2*M*(m@O(q(a,b),d[b])) for a,b in I]; dev=max(abs(x-y) for x,y in zip(lhs,rhs)); R=M*sum(map(n2,r))/M**2; C=M*sum(n2(e.mean(0)[b]) for b in range(M))/M**2
    assert max(far,own,dev)<1e-3 and max(R,C)<=(.5+.5/M)+1e-6 and n2(m)<=1/M+1e-6 and abs(R+C-n2(m)-1)<1e-9; return f"other places {far:.0e}, own place {own:.0e}, equation for Q(r)+Q(d) {dev:.0e}; row means {R:.4f}, column means {C:.4f} <= {.5+.5/M:.4f}, |mean|^2 {n2(m):.4f} <= {1/M:.4f}"
mus={g:grid(*g)[0] for g in ((2,2),(2,5),(3,3),(3,4),(4,4))}; print("mu on grids: "+", ".join("%dx%d %.7f"%(a,b,v) for (a,b),v in mus.items())); assert mus[3,3]>1-1e-8 and mus[3,4]<.96 and mus[4,4]<.91
print("formulas of the grid lemma on the exact 3x3 vector: "+steps(3)); e1=grid(3,3,(4,))[0]; print("3x3 with one empty site %.6f"%e1); assert e1<1
c1=grid(3,3,spin=False)[0]; print("control, no spin: %.6f (must be 1)"%c1); assert abs(c1-1)<1e-8
# ---- full space. rows: up configuration, columns: down configuration
def ann(V):
    x=np.arange(1<<V); o=[]
    for y in range(V): s=x[(x>>y)&1==1]; o.append(sp.csr_matrix(((-1.)**np.array([bin(int(a)&((1<<y)-1)).count("1") for a in s]),(s^(1<<y),s)),shape=(1<<V,)*2))
    return o
def state(Lx,Ly,D0,t2,mu):
    px,py=[a.ravel() for a in np.meshgrid(2*np.pi*np.arange(Lx)/Lx,2*np.pi*(np.arange(Ly)+.5)/Ly,indexing="ij")]; De=D0*(np.cos(px)-np.cos(py)); xi=-2*(np.cos(px)+np.cos(py))-4*t2*np.cos(px)*np.cos(py)-mu; E=np.hypot(xi,De)
    u=np.where(xi>=0,np.sqrt((1+xi/E)/2),abs(De)/np.sqrt(2*E*(E+abs(xi)))); return px,py,u,De/(2*E*u),D0/E.max(),abs(np.sin((px+py)/2)*np.sin((px-py)/2))
doubles={}
def run(Lx,Ly,D0,z,eps,site=None):                 # site = q: instead of the d-wave state pairs that sit almost on one site, v^2 = q; returns the two sides of (few)
    V=Lx*Ly; px,py,u0,v,a0,g=state(Lx,Ly,D0,-.3,-.9)
    if site: v=np.sqrt(site)+.002*(np.cos(px)-np.cos(py)); u0=np.sqrt(1-v*v); a0=0
    assert (np.minimum(u0,abs(v))>=a0*g-1e-12).all(); w=np.hypot(u0,z*v); u,v=u0/w,z*v/w; assert (u>=a0/max(1,z)*g-1e-12).all()
    X,Y=np.divmod(np.arange(V),Ly); e=np.exp(1j*(np.outer(px,X)+np.outer(py,Y)))/np.sqrt(V); c=ann(V); cd=[a.T.tocsr() for a in c]; n=1<<V; x=np.arange(n); pc=np.array([bin(a).count("1") for a in x]); sg=(-1.)**pc
    L=lambda o,k:sum(a*q for a,q in zip(o,k)).tocsr(); up=lambda A,F:A@F; dn=lambda A,F:(A@(sg[:,None]*F).T).T; n2=lambda A:float(np.vdot(A,A).real)
    F=np.zeros((n,n),complex); F[0,0]=1
    for p in range(V): F=u[p]*F+v[p]*up(L(cd,e[p]),dn(L(cd,e[p].conj()),F))
    bits=[((x>>y)&1).astype(np.int8) for y in range(V)]; dbl=sum(np.outer(b,b) for b in bits); P=dbl==0; Ps=F*P; W=n2(Ps); nn=float((abs(Ps)**2*(pc[:,None]+pc)).sum())/W/V; Fy=[F*(dbl==1)*np.outer(b,b) for b in bits]; D=sum(map(n2,Fy))/V/W; sing=0
    for y in range(V):                           # exchange of the auxiliary spin and the spin at y must change the sign of (psi,psi')
        a,b=up(c[y],Fy[y]),dn(c[y],Fy[y]); h=bits[y]*.5; s=h[:,None]-h; sing=max(sing,n2(a/2+s*a+dn(cd[y],up(c[y],b))+a)+n2(b/2-s*b+up(cd[y],dn(c[y],a))+b))
    rel=wrong=lhs=0.; A=0*F; strip=0*F; S=u0<eps
    for p in range(V):
        k,mk=L(c,e[p].conj()),L(cd,e[p].conj()); a=sum(e[p,y].conj()*up(c[y],Fy[y]) for y in range(V)); b=sum(e[p,y].conj()*dn(c[y],Fy[y]) for y in range(V)); q=up(k,Ps)
        rel=max(rel,n2(u[p]*a+u[p]*q-v[p]*dn(mk,Ps)*P),n2(u[p]*b+u[p]*dn(k,Ps)+v[p]*up(mk,Ps)*P)); wrong=max(wrong,n2(u[p]*q-v[p]*dn(mk,Ps)*P)); lhs+=u[p]**2*(n2(a)+n2(b))
        if S[p]: strip+=up(L(cd,e[p]),q+a)*P
        else: A+=v[p]/u[p]*up(L(cd,e[p]),dn(mk,Ps))*P
    if site: return lhs/V/W,2-nn
    vec=n2(pc[:,None]*Ps-A-strip)/W; o=np.vdot(Ps,A).real/W/V; s=S.mean(); low=nn/2-s-np.sqrt(s*D); assert max(rel,sing,vec)<1e-20 and wrong>1e-4 and lhs<=(2-nn)*V*W and o>=low
    for k in range(V//2+1): m=np.outer(pc==k,pc==k); doubles[Lx,Ly,D0,2*k]=n2(F*(dbl==1)*m)/V/n2(Ps*m)
    print("%dx%d gap %.1f z=%.0f: n=%.3f; residuals: one-electron relation %.0e, singlet %.0e, order equation %.0e; control without the double sites %.1e; weighted sum %.3f <= %.3f; order %.4f >= %.4f"%(Lx,Ly,D0,z,nn,rel,sing,vec,wrong,lhs/V/W,2-nn,o,low))
run(4,2,.4,1,.3); run(4,2,.4,4,.1); run(3,3,.1,3,.1); run(3,3,.4,1,.3)
for q in (.7,.9): l,b=run(4,2,.4,1,0,q); print("pairs almost on one site, v^2=%.1f: weighted sum %.3f <= 2-n = %.3f; control, constant 1-n = %.3f must fail"%(q,l,b,b-1)); assert b-1<l<=b
print("share of one double site at fixed N, D_N: "+", ".join("%dx%d gap %.1f N=%d %.6f"%(*k,v) for k,v in doubles.items() if k[3]>=4)); d=doubles
for L in (4,6,10,20):
    px,py,u,v,a0,g=state(L,L,.4,-.3,-.9); f=lambda q:np.roll(q.reshape(L,L),(L//2,L//2),(0,1)).ravel(); lp=np.log(abs(v*f(u)-f(v)*u)/2).sum(); c0=np.log(8/a0); ms=np.log(g).sum()/L/L; t=""
    if L<=6: x,y=np.divmod(np.arange(L*L),L); A=(x+y)%2==0; M=np.exp(1j*(np.subtract.outer(x[A],x[~A])[...,None]*px+np.subtract.outer(y[A],y[~A])[...,None]*py))@(v/u)/L/L; q=2*np.linalg.slogdet(M)[1]+2*np.log(u).sum(); assert abs(q-lp)<1e-6; t=", direct determinant %.6f"%q
    assert lp>=-c0*L*L and abs(ms+2*(1-1/L)*np.log(2))<1e-9; print("half filling %dx%d: log of one configuration %.6f%s >= %.1f"%(L,L,lp,t,-c0*L*L))
print("passed, peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))
