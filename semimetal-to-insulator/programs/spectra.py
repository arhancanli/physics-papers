# Exact diagonalisation (floating point): selection rule of Theorem 3 with controls, relation (2.3), the bound of Lemma 3.1, normalisation of (1.1), inequality (1.5).
# Tests only; the proofs do not use this program.   usage: python3 spectra.py
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, resource, sys
def occ(m): return bin(m).count('1')
class Fock:                      # product basis up x down, up operators first (sign (-1)^nu for down operators)
    def __init__(s,V): s.V=V; s.b=[np.array(sorted(sum(1<<i for i in c) for c in itertools.combinations(range(V),n)),dtype=np.int64) for n in range(V+1)]
    def c(s,x,n):                # annihilation of x on n particles of one spin -> n-1
        b=s.b[n]; k=np.nonzero((b>>x)&1)[0]; sg=np.array([1-2*(occ(int(m)&((1<<x)-1))&1) for m in b[k]],float)
        return sp.csr_matrix((sg,(np.searchsorted(s.b[n-1],b[k]^(1<<x)),k)),shape=(len(s.b[n-1]),len(b)))
    def hop(s,x,y,n):            # c*_x c_y
        if n==0: return sp.csr_matrix((1,1))
        return (s.c(x,n).T@s.c(y,n)).tocsr()
def ham(F,T,U,nu,nd):
    V=F.V; K=[]
    for n in (nu,nd):
        M=sp.csr_matrix((len(F.b[n]),)*2,dtype=complex)
        for x in range(V):
            for y in range(V):
                if T[x,y]!=0: M=M-T[x,y]*F.hop(x,y,n)
        K.append(M)
    q=sum((((F.b[nu]>>x)&1)[:,None]+((F.b[nd]>>x)&1)[None,:]-1)**2 for x in range(V)).ravel()*U/2
    return (sp.kron(K[0],sp.identity(len(F.b[nd])))+sp.kron(sp.identity(len(F.b[nu])),K[1])+sp.diags(q)).tocsr()
def cur(F,bonds,w,nu,nd):        # sum_b w_b i sum_s (c*_x c_y - c*_y c_x)
    f=lambda n: sum((wb*1j*(F.hop(x,y,n)-F.hop(y,x,n)) for (x,y),wb in zip(bonds,w)),sp.csr_matrix((len(F.b[n]),)*2,dtype=complex))
    return (sp.kron(f(nu),sp.identity(len(F.b[nd])))+sp.kron(sp.identity(len(F.b[nu])),f(nd))).tocsr()
def pair(F,x,y,nu,nd):           # P = c*_xu c*_yd - c*_xd c*_yu : (nu,nd)->(nu+1,nd+1)
    s=(-1)**nu; up=lambda z:F.c(z,nu+1).T; dn=lambda z:F.c(z,nd+1).T
    return (s*sp.kron(up(x),dn(y))+s*sp.kron(up(y),dn(x))).tocsr()
cyc=lambda n:[(i,(i+1)%n) if i%2==0 else ((i+1)%n,i) for i in range(n)]
def Tm(V,bonds,ph=None):
    T=np.zeros((V,V),complex)
    for k,(x,y) in enumerate(bonds): a=1. if ph is None else np.exp(1j*ph[k]); T[x,y]=a; T[y,x]=np.conj(a)
    return T
def lanczos_low(H,v,m=45):
    n0=np.linalg.norm(v)
    if n0<1e-10: return None,0
    Q=[v/n0]; a=[];b=[]
    for j in range(min(m,len(v))):
        r=H@Q[-1]; a.append(np.vdot(Q[-1],r).real); r=r-a[-1]*Q[-1]-(b[-1]*Q[-2] if b else 0)
        for _ in range(2):
            for u in Q: r=r-np.vdot(u,r)*u
        nb=np.linalg.norm(r)
        if nb<1e-9: break
        b.append(nb); Q.append(r/nb)
    e,U=np.linalg.eigh(np.diag(a)+np.diag(b[:len(a)-1],1)+np.diag(b[:len(a)-1],-1)); return e,n0**2*abs(U[0])**2
def gsv(H):
    if H.shape[0]<1000: e,U=np.linalg.eigh(H.toarray()); return e[0],U[:,0]
    e,U=sl.eigsh(H,k=1,which='SA',tol=1e-10,v0=np.random.default_rng(0).standard_normal(H.shape[0])); return e[0],U[:,0]
def twocharge(F,T,U):
    V=F.V; a=(V+3)//2; b=V+2-a; n=V//2; return gsv(ham(F,T,U,a,b))[0]-gsv(ham(F,T,U,n,V-n))[0]
def optical(name,V,bonds,w,U,ph=None,N=None,control=False):
    F=Fock(V); T=Tm(V,bonds,ph); M=V if N is None else N; n=M//2; H=ham(F,T,U,n,M-n); e0,g=gsv(H); J=cur(F,bonds,w,n,M-n)
    e,wt=lanczos_low(H,J@g); k=np.nonzero((wt>1e-9)&(e>e0+1e-5))[0] if e is not None else []
    r=twocharge(F,T,U); low=e[k[0]]-e0 if len(k) else float('nan')
    print('%-30s N=%2d U=%5.1f  lowest absorption %8.4f   E(V+2)-E(V) %8.4f   %s'%(name,M,U,low,r,'ok (>=)' if low>=r-1e-6 else 'BELOW the two-electron gap'),flush=True)
    need((low>=r-1e-6)!=control,name)
def liebwu(U):                   # charge gap of the infinite chain, t=1 (Lieb, Wu 1968): (16/U) int_1^oo sqrt(y^2-1)/sinh(2 pi y/U) dy
    y=1+np.linspace(0,1,400001)[1:]*8*U; f=np.sqrt(y*y-1)/np.sinh(2*np.pi*y/U); return 16/U*f.sum()*(y[1]-y[0])
BAD=[]; N_OK=[0]
def need(c,what):
    if not c: BAD.append(what); print('   FAILED:',what)
if __name__=="__main__":
    print('1. selection rule: lowest energy reached by the current from the ground state')
    cube=[(i,i^(1<<b)) for i in range(8) for b in range(3) if occ(i)%2==0]; dl={0:1.,1:-.5,2:-.5}; wc=[dl[b] for i in range(8) for b in range(3) if occ(i)%2==0]
    r=lambda n:[1. if i%2==0 else -1. for i in range(n)]
    for U in (0.5,4.,8.,15.): optical('ring 6',6,cyc(6),r(6),U)
    for U in (4.,15.): optical('ring 8',8,cyc(8),r(8),U); optical('honeycomb 2x2 torus',8,cube,wc,U)
    n10=[(0,1),(2,1),(2,3),(4,3),(4,5),(0,5),(4,6),(7,6),(7,8),(9,8),(9,3)]; n10=[(0,1),(2,1),(2,3),(4,3),(4,5),(0,5),(6,3),(6,7),(8,7),(8,9),(4,9)]
    sub={0:0,2:0,4:0,6:0,8:0}; n10=[(x,y) for x,y in n10]
    optical('two hexagons, open (10 sites)',10,n10,[.5,-1.,.5,.3,-1.,.5,1.,-.5,.5,-.5,.7],8.)
    for n in (6,8,10): optical('ring %d'%n,n,cyc(n),r(n),10.)
    for U in (10.,15.): print('   infinite chain, U=%.0f: exact optical gap = charge gap (Lieb, Wu) %.4f ; bound 2 Delta = %.4f'%(U,liebwu(U),2*np.sqrt((U/2-2)**2-8))); need(2*np.sqrt((U/2-2)**2-8)<liebwu(U),'chain')
    print('  CONTROLS: the absorption must begin below the two-electron gap')
    optical('triangle, flux .7',3,[(0,1),(1,2),(2,0)],[1.,1.,1.],15.,[.7/3]*3,None,True); optical('two triangles',5,[(0,1),(1,2),(2,0),(2,3),(3,4),(4,2)],[1.,.3,-.2,.7,.5,.1],15.,None,None,True)
    optical('hexagon with flux 1.1',6,cyc(6),r(6),15.,[(1.1/6)*(1 if i%2==0 else -1) for i in range(6)],None,True)
    optical('doped honeycomb 2x2',8,cube,wc,15.,None,6,True); optical('doped ring 6, bond current',6,cyc(6),[1.,0,0,0,0,0],15.,None,4,True)
    print('  attraction, honeycomb 2x2, U = -8: the one-electron gap says nothing')
    F=Fock(8); T=Tm(8,cube); e=[gsv(ham(F,T,-8.,a,b))[0] for a,b in ((4,4),(5,4),(4,3),(5,5))]
    print('   E(V+1)+E(V-1)-2E(V) = %.4f   E(V+2)-E(V) = %.4f'%(e[1]+e[2]-2*e[0],e[3]-e[0])); need(e[1]+e[2]-2*e[0]>5 and e[3]-e[0]<.3,'attraction')
    print('2. ring 6, full Fock space, positive temperature: <j_b(s) j_b2(0)> = 2 <P*_b(s) P_b2(0)>, and the bound of Lemma 3.1')
    V=6; F=Fock(V); bonds=cyc(6); T=Tm(V,bonds).real; wK,vK=np.linalg.eigh(abs(T))
    for U,beta in ((10.,3.),(12.,3.),(20.,2.)):
        sec=[(a,b) for a in range(V+1) for b in range(V+1)]; E={k:np.linalg.eigvalsh(ham(F,T,U,*k).toarray()) for k in sec}; emin=min(e[0] for e in E.values()); Z=sum(np.exp(-beta*(e-emin)).sum() for e in E.values())
        dw=np.sqrt((U/2-wK)**2-2*wK**2); cw=(U/2+(2**.5-1)*wK)/dw; Gs=lambda s:(vK*(cw*(np.exp(-dw*s)+np.exp(-dw*(beta-s)))/(1-np.exp(-dw*beta))))@vK.T
        taus=(0.,.05,.2,.5,1.,beta/2); fj=np.zeros((len(taus),V)); fp=np.zeros((len(taus),V)); vec=lambda k:np.linalg.eigh(ham(F,T,U,*k).toarray())[1]
        for a,b in sec:                                     # one sector at a time
            e=E[a,b]-emin; X=vec((a,b)); j0=X.conj().T@(cur(F,[bonds[0]],[1.],a,b)@X); up=a<V and b<V
            if up: Y=vec((a+1,b+1)); e2=E[a+1,b+1]-emin; p0=Y.conj().T@(pair(F,*bonds[0],a,b)@X)
            for b2 in range(V):
                w=(j0*(X.conj().T@(cur(F,[bonds[b2]],[1.],a,b)@X)).T).real; u=(p0.conj()*(Y.conj().T@(pair(F,*bonds[b2],a,b)@X))).real if up else None
                for i,tau in enumerate(taus):
                    fj[i,b2]+=np.exp(-(beta-tau)*e)@w@np.exp(-tau*e)
                    if up: fp[i,b2]+=np.exp(-tau*e2)@u@np.exp(-(beta-tau)*e)
        fj/=Z; fp/=Z; err=abs(fj-2*fp).max(); rat=[]
        for i,tau in enumerate(taus):
            G=Gs(tau)
            for b2 in range(V): (x,y),(x2,y2)=bonds[0],bonds[b2]; rat.append(abs(fp[i,b2])/(2*(G[x,x2]*G[y,y2]+G[x,y2]*G[y,x2])))
        print('  U=%4.0f beta=%.0f: max |<jj>-2<P*P>| = %.1e ; max |<P*P>|/bound = %.4f (must be <= 1)'%(U,beta,err,max(rat)),flush=True); need(err<1e-12 and max(rat)<=1,'part 2')
    print('3. free electrons, honeycomb: sigma(p0) = (1/(p0 A)) [<D> - int e^{ip0 s} <J(s)J>], must tend to 1/4')
    L=1200; ks=(np.arange(L)+.5)/L*2*np.pi; dv=[(1.,0.),(-.5,3**.5/2),(-.5,-3**.5/2)]; A=L*L*3*3**.5/2; p0s=(.4,.2,.1,.05); Dd=0; sm=np.zeros(len(p0s))
    for k2 in ks:                                           # one row of momenta at a time
        ph=[0*ks,ks,0*ks+k2]; f=sum(np.exp(1j*p) for p in ph); df=sum(1j*d[0]*np.exp(1j*p) for d,p in zip(dv,ph)); d2=sum(-d[0]**2*np.exp(1j*p) for d,p in zip(dv,ph)); ep=abs(f); u=np.conj(f)/ep
        Dd+=2*(-(d2*u).real).sum(); M=2*((df*u).imag**2); sm+=[(M*4*ep/(4*ep**2+p0**2)).sum() for p0 in p0s]
    for p0,x in zip(p0s,sm): sg=(Dd-x)/(p0*A); print('  p0=%.2f sigma=%.5f'%(p0,sg))
    need(abs(sg-.25)<2e-3,'normalisation')
    print('4. inequality (1.5): <rho* rho> g / sum_b t |f_x-f_y|^2 for 200 random complex f, must be <= 1'); rng=np.random.default_rng(3)
    for name,V,b in (('ring 6',6,cyc(6)),('ring 8',8,cyc(8)),('honeycomb 2x2',8,cube)):
        for U in (4.,12.):
            F=Fock(V); T=Tm(V,b); n=V//2; g=gsv(ham(F,T,U,n,n))[1]; gap=twocharge(F,T,U); bits=lambda x:((F.b[n]>>x)&1)
            q=[(bits(x)[:,None]+bits(x)[None,:]-1).ravel().astype(float) for x in range(V)]; w=0
            for _ in range(200):
                f=rng.standard_normal(V)+1j*rng.standard_normal(V); v=sum(f[x]*q[x] for x in range(V))*g; w=max(w,np.vdot(v,v).real*gap/sum(abs(f[x]-f[y])**2 for x,y in b))
            print('  %-14s U=%4.0f: %.4f'%(name,U,w)); need(w<=1,'(1.5)')
    print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('RESULT ok' if not BAD else 'RESULT FAILED '+str(BAD))
