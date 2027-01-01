# Tests with true fermion operators for the paper no-flux-every-doping (floating point, one process; no part of a proof).
# True fermion operators with Jordan-Wigner signs, N = 2 on a square and on a ladder, N = 4 on a path.
import numpy as np, itertools, sys, time, resource
from scipy import sparse as sp
from scipy.sparse.linalg import eigsh
rng=np.random.default_rng(20270102); T0=time.time(); FAIL=[]
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576
def guard():
    if peak()>280: print("STOP memory",peak()); sys.exit(3)
def say(name,ok,txt,control=False):
    good = (not ok) if control else ok
    print(("ok   " if good else "FAIL ")+("[control must fail] " if control else "")+name+": "+txt,flush=True)
    if not good: FAIL.append(name)
    guard()
def grid(*dims):
    S=list(itertools.product(*[range(n) for n in dims])); idx={s:i for i,s in enumerate(S)}; B=[];bi={}
    for s in S:
        for j in range(len(dims)):
            q=list(s);q[j]+=1;q=tuple(q)
            if q in idx: bi[(s,j)]=len(B);B.append((idx[s],idx[q]))
    F=[]
    for s in S:
        for i in range(len(dims)):
            for j in range(i+1,len(dims)):
                p=list(s);p[i]+=1;p=tuple(p);q=list(s);q[j]+=1;q=tuple(q)
                if (s,i) in bi and (s,j) in bi and (p,j) in bi and (q,i) in bi:
                    F.append([(bi[(s,i)],1),(bi[(p,j)],1),(bi[(q,i)],-1),(bi[(s,j)],-1)])
    return len(S),B,F
# ---------- bosons
def bosons(n,B,M,amp):            # amp[l] multiplies b_w^* b_v (hole v->w); returns -sum(amp b_w^*b_v + h.c.)
    C=[sum(1<<i for i in c) for c in itertools.combinations(range(n),M)]; ix={c:i for i,c in enumerate(C)}
    H=np.zeros((len(C),len(C)),complex)
    for l,(v,w) in enumerate(B):
        for c in C:
            if c>>v&1 and not c>>w&1:
                d=c^(1<<v)^(1<<w); H[ix[d],ix[c]]-=amp[l]; H[ix[c],ix[d]]-=np.conj(amp[l])
    return H
def eb(n,B,M,amp): return 0. if M in (0,n) else float(np.linalg.eigvalsh(bosons(n,B,M,amp))[0])
# ---------- electrons
def singlet(k):                   # random real unit vector of total spin 0 on k spins 1/2
    if k==0: return np.ones(1)
    sx=np.array([[0,1],[1,0]])/2;sy=np.array([[0,-1j],[1j,0]])/2;sz=np.diag([.5,-.5]); S2=0
    for s in (sx,sy,sz):
        tot=sum(np.kron(np.kron(np.eye(2**i),s),np.eye(2**(k-1-i))) for i in range(k)); S2=S2+tot@tot
    e,v=np.linalg.eigh(S2.real); Z=v[:,e<1e-9]; x=Z@rng.normal(size=Z.shape[1]); return x/np.linalg.norm(x)
class El:
    def __init__(s,n,B,F,N,Ne,fixed):
        s.n,s.B,s.F,s.N=n,B,F,N; no=0; s.a=[]; s.orb={}
        for v in range(n): s.a.append(no);no+=1
        for l in range(len(B)):
            for r in range(1,N):
                for e in (0,1): s.orb[(l,r,e)]=no;no+=1       # e=0 tail end, 1 head end
        s.no=no; up=sum(1<<(2*o) for o in range(no))
        if not fixed:
            h=np.array([sum(1<<(2*o) for o in c) for c in itertools.combinations(range(no),Ne//2)],np.int64)
            st=(h[:,None]|(h[None,:]<<1)).ravel()
        else:                                                  # one electron in each (l,r)
            lr=sorted({k[:2] for k in s.orb}); st=np.zeros(1,np.int64)
            for k in lr: st=np.concatenate([st|(1<<(2*s.orb[k+(e,)]+z)) for e in (0,1) for z in (0,1)])
            m=Ne-len(lr); site=np.array([sum(1<<q for q in c) for c in itertools.combinations(range(2*n),m)],np.int64)
            st=np.concatenate([st|x for x in site]) if len(site) else st
            st=st[np.bitwise_count(st&up)==Ne//2]
        s.st=np.sort(st); s.dim=len(st); s.cells=[]
        for v in range(n):
            bd=[(l,0) for l,b in enumerate(B) if b[0]==v]+[(l,1) for l,b in enumerate(B) if b[1]==v]; lst={}
            for nu in itertools.product(range(N),repeat=len(bd)):
                for occ in (0,1):
                    A=[s.a[v]]*occ
                    for (l,e),k in zip(bd,nu): A+=[s.orb[(l,r,e)] for r in range(1,N) if (r<=k)==(e==1)]
                    if len(A)%N==0: lst[(occ,)+nu]=(sorted(A),singlet(len(A)))
            mask=3<<(2*s.a[v])
            for l,e in bd:
                for r in range(1,N): mask|=3<<(2*s.orb[(l,r,e)])
            s.cells.append((bd,lst,mask))
    def pats(s,A,vec):
        k=len(A); out=[]
        for i,c in enumerate(vec):
            if abs(c)>1e-12: out.append((c,[2*o+(i>>(k-1-j)&1) for j,o in enumerate(A)]))
        return out
    def cell(s,v,X,da=0,turn={}):   # X=(col,bits,coef) -> sum_A E_v(A',A) X
        bd,lst,mask=s.cells[v]; col,bits,co=X; C=[];Bt=[];V=[]
        for key,(A,vec) in lst.items():
            occ=key[0]+da
            if occ not in (0,1): continue
            new=(occ,)+tuple((k+turn.get(l,0))%s.N for (l,e),k in zip(bd,key[1:]))
            A2,vec2=lst[new]
            for c,mo in s.pats(A,vec):
                pat=sum(1<<m for m in mo); sel=np.nonzero((bits&mask)==pat)[0]
                if not len(sel): continue
                b=bits[sel].copy(); sg=np.ones(len(sel))
                for m in mo: sg*=1.-2.*(np.bitwise_count(b&((1<<m)-1))&1).astype(float); b^=1<<m
                for c2,mo2 in s.pats(A2,vec2):
                    b2=b.copy(); s2=sg.copy()
                    for m in reversed(mo2): s2*=1.-2.*(np.bitwise_count(b2&((1<<m)-1))&1).astype(float); b2^=1<<m
                    C.append(col[sel]);Bt.append(b2);V.append(co[sel]*s2*c*c2)
        if not C: return (np.zeros(0,int),np.zeros(0,np.int64),np.zeros(0))
        return np.concatenate(C),np.concatenate(Bt),np.concatenate(V)
    def start(s,bonds):             # R_l for the listed bonds
        ok=np.ones(s.dim,bool)
        for l in bonds:
            g=np.zeros(s.dim,bool)
            for k in range(s.N):
                t=np.ones(s.dim,bool)
                for r in range(1,s.N):
                    for e in (0,1):
                        nn=np.bitwise_count((s.st>>(2*s.orb[(l,r,e)]))&3); t&= nn==(1 if (r<=k)==(e==1) else 0)
                g|=t
            ok&=g
        i=np.nonzero(ok)[0]; return i,s.st[i],np.ones(len(i))
    def mat(s,X):
        c,b,v=X; r=np.searchsorted(s.st,b); assert np.all(s.st[r]==b) if len(b) else True
        return sp.coo_matrix((v,(r,c)),shape=(s.dim,s.dim)).tocsr()
    def build(s):
        s.P=[s.mat(s.cell(v,s.start([]))) for v in range(s.n)]
        s.T=[s.mat(s.cell(v,s.cell(w,s.start([l]),-1,{l:1}),1,{l:1})) for l,(v,w) in enumerate(s.B)]
        s.Bp=[]
        for f in s.F:
            tr=dict(f); X=s.start(list(tr)); corners=sorted({x for l in tr for x in s.B[l]})
            for v in corners: X=s.cell(v,X,0,{l:tr[l] for l,e in s.cells[v][0] if l in tr})
            s.Bp.append(s.mat(X))
        q=np.zeros(s.dim)
        for l in range(len(s.B)):
            n_=[[np.bitwise_count((s.st>>(2*s.orb[(l,r,e)]))&3).astype(int) for e in (0,1)] for r in range(1,s.N)]
            q+=sum((x[0]+x[1]-1.)**2 for x in n_); one=np.all([x[0]+x[1]==1 for x in n_],axis=0)
            for i in range(len(n_)):
                for j in range(i+1,len(n_)): q+=one*(n_[i][0]==1)*(n_[j][1]==1)
        s.Q=q; return s
    def phased(s,M,th,chi,eta=None):   # Peierls: th for the site electron, chi[l,r] for each bond electron that turns
        m=M.tocoo(); ph=np.full(len(m.data),float(th))
        if chi is not None:
            for (l,r,e),o in s.orb.items():
                if e==1: ph+=chi[l][r-1]*(np.bitwise_count((s.st[m.row]>>(2*o))&3).astype(float)-np.bitwise_count((s.st[m.col]>>(2*o))&3))
        if eta is not None:            # extra phase that depends on the occupation patterns before and after
            pos=sum(3<<(2*o) for o in s.orb.values()); key=lambda b:(np.bitwise_count((b>>0)&0x5555555555555555&pos)*0+hashpat(s,b))
            ph+=eta*np.cos(key(s.st[m.row])*1.7+key(s.st[m.col])*2.3)
        return sp.coo_matrix((m.data*np.exp(1j*ph),(m.row,m.col)),shape=m.shape).tocsr()
    def H(s,J,U,K,t,th,chi=None,eta=(0,0),chiB=True):
        h=sp.diags(U*s.Q+J*s.n).tocsr().astype(complex)
        for P in s.P: h=h-J*P
        for l,T in enumerate(s.T): h=h-t*(lambda X:X+X.conj().T)(s.phased(T,th[l],chi,eta[0] or None))
        for B in s.Bp:
            X=s.phased(B,0.,chi if chiB else None,eta[1] or None); h=h+(K/4)*(2*(B.T@B)-X-X.conj().T)
        return h
def hashpat(s,b):                      # a number that depends on the occupation pattern only (not on spins)
    x=np.zeros(len(b))
    for o in range(s.no): x+=(o+1)**1.5*np.bitwise_count((b>>(2*o))&3).astype(float)
    return x
def low(h,k=6):
    v0=rng.normal(size=h.shape[0]); return np.sort(eigsh(h,k=k,which='SA',ncv=60,v0=v0,tol=1e-10,return_eigenvectors=False))
def curl(F,th): return np.array([sum(x*th[l] for l,x in f) for f in F])
def classes(n,B):                      # one representative of each Z_2 gauge class: free signs outside a spanning tree
    seen={0};tree=set();go=True
    while go:
        go=False
        for l,(v,w) in enumerate(B):
            if (v in seen)!=(w in seen): seen|={v,w};tree.add(l);go=True
    free=[l for l in range(len(B)) if l not in tree]
    for s in itertools.product((1,-1),repeat=len(free)):
        u=np.ones(len(B));u[free]=s;yield u
J,U,K,t=7.,7.5,1.3,1.
def bound(n,B,F,Nh,th,et,ep,N=2,fac=.5,pw=None):
    e=[eb(n,B,M,np.ones(len(B))) for M in range(n+1)]; mu=e[Nh]-e[Nh-1]; pw=N if pw is None else pw
    emu=min(eb(n,B,M,np.exp(1j*pw*th))-mu*M for M in range(n+1)); e0=min(e[M]-mu*M for M in range(n+1))
    return e[Nh]+fac/N**2*(emu-e0)-.5*(t*len(B)*et**2+K/2*len(F)*ep**2),e[Nh],mu
for name,dims,Ne,fixed in (("square, all n_l",(2,2),6,False),("ladder 2x3, n_l=1",(2,3),8,True)):
    n,B,F=grid(*dims); S=El(n,B,F,2,Ne,fixed).build(); Nh=len(B)+n-Ne
    nn=sum(x.nnz for x in S.T+S.Bp+S.P)
    com=max([abs(P@X-X@P).max() for P in S.P for X in S.T+S.Bp]+[abs(P@P-P).max() for P in S.P]+[abs(X@X).max() for X in S.T])
    say(name+" algebra",com<1e-12,f"dim {S.dim}, {Nh} holes, P_v projections that commute with T_l and B_p, T_l^2=0: {com:.1e}")
    th=rng.uniform(-np.pi,np.pi,len(B)); ref=low(S.H(J,U,K,t,th)); dev=0
    for _ in range(2):
        chi=rng.uniform(-np.pi,np.pi,(len(B),1)); dev=max(dev,abs(low(S.H(J,U,K,t,th,chi))-ref).max())
    say(name+" bond paths",dev<1e-7,f"random field, faces {np.round(curl(F,th),2)}: 6 lowest levels change by {dev:.1e} when every bond electron gets random phases")
    lev=[]
    for u in classes(n,B):
        f=sum((K/2)*(1-np.prod([u[l] for l,_ in p])) for p in F); lev+=list(np.linalg.eigvalsh(bosons(n,B,Nh,u*np.exp(1j*th)))+f)
    lev=np.sort(lev); d=abs(lev[:3]-ref[:3]).max()
    say(name+" map",d<1e-7,f"3 lowest levels = holes as bosons in Z_2 fields plus faces, difference {d:.1e}; E = {ref[0]:.5f}")
    d=abs(low(S.H(J,U,K,t,th,chi,chiB=False))-ref).max()
    say(name+" phases of bond electrons left out in the face term only",d<1e-4,f"levels move by {d:.3f}",control=True)
    w=9
    for _ in range(4):
        th=rng.uniform(-1,1,len(B))*rng.choice([.3,1,3]); et,ep=rng.uniform(0,.6,2); E=low(S.H(J,U,K,t,th,chi,(et,ep)),2)[0]
        w=min(w,E-bound(n,B,F,Nh,th,et,ep)[0])
    say(name+" Lemma 13",w>-1e-8,f"4 random fields with random extra phases for each pair of patterns: energy minus bound >= {w:.4f}")
    if name[0]=="l":               # coupling of spins to a field that varies inside a cell: second order only on singlet cells
        up=[np.bitwise_count(S.st>>(2*o)&1).astype(float)-np.bitwise_count(S.st>>(2*o+1)&1) for o in range(S.no)]
        W=sum(h*x for h,x in zip(rng.uniform(-1,1,S.no),up)); h0=S.H(J,U,K,t,np.zeros(len(B))); e=[low(h0+sp.diags(l*W),2)[0] for l in (0,.2,.4)]
        r=(e[2]-e[0])/(e[1]-e[0]); say(name+" spins in a field",3.3<r<4.7,f"energy change {e[1]-e[0]:.5f}, {e[2]-e[0]:.5f} for field 0.2, 0.4: ratio {r:.2f} (4 = second order)")
        X=np.bitwise_count(S.st>>(2*S.a[0])&3).astype(float); e=[low(h0+sp.diags(l*X),2)[0] for l in (0,.2,.4)]; r=(e[2]-e[0])/(e[1]-e[0])
        say(name+" a site energy linear in the field",3.3<r<4.7,f"ratio {r:.2f} (2 = linear: the proposition on other couplings does not cover it)",control=True)
        # ring exchange: write the singlet projection of a cell with four electrons as sum c_pi pi (permutations of the spins), give pi and its inverse opposite phases
        perms=list(itertools.permutations(range(4))); inv=[perms.index(tuple(np.argsort(p))) for p in perms]; M=[]
        for p in perms:
            m=np.zeros((16,16))
            for i in range(16):
                z=[i>>(3-j)&1 for j in range(4)]; m[sum(z[p[j]]<<(3-j) for j in range(4)),i]=1
            M.append(m)
        phi=rng.uniform(-1,1,24); phi=(phi-phi[inv])/2; cells=[]
        for v in range(n):
            for key,(A,vec) in S.cells[v][1].items():
                if len(A)==4:
                    c=np.linalg.lstsq(np.array([m.ravel() for m in M]).T,np.outer(vec,vec).ravel(),rcond=None)[0]; c=(c+c[inv])/2
                    cells.append((v,A,c)); assert abs(sum(x*m for x,m in zip(c,M))-np.outer(vec,vec)).max()<1e-12
        def ring(x):
            R=[];C=[];V=[]
            for v,A,c in cells:
                W=sum(y*(np.exp(1j*x*p)-1)*m for y,p,m in zip(c,phi,M)); mask=S.cells[v][2]
                pat=[sum(1<<(2*o+(i>>(3-j)&1)) for j,o in enumerate(A)) for i in range(16)]
                for i in range(16):
                    col=np.nonzero((S.st&mask)==pat[i])[0]; sg=sgn(S.st[col],A,i)
                    for k in range(16):
                        if abs(W[k,i])>1e-14 and bin(i).count("1")==bin(k).count("1"):
                            b2=S.st[col]^pat[i]^pat[k]; R.append(np.searchsorted(S.st,b2));C.append(col);V.append(W[k,i]*sg*sgn(b2,A,k))
            return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(S.dim,S.dim))
        def sgn(b,A,i):                    # sign of removing the four electrons of A one after the other
            g=np.ones(len(b)); b=b.copy()
            for j,o in enumerate(A):
                m=2*o+(i>>(3-j)&1); g*=1.-2.*(np.bitwise_count(b&((1<<m)-1))&1).astype(float); b^=1<<m
            return g
        W=[ring(x) for x in (.2,.4)]; PW=max(abs(sum(W0.conj().T-W0 for W0 in W)).max(),0); e=[low(h0,2)[0]]+[low(h0-J*w0,2)[0] for w0 in W]; r=(e[2]-e[0])/(e[1]-e[0])
        say(name+" ring exchange with phases inside the projection",PW<1e-12 and 3.3<r<4.7,f"{len(cells)} cell states with four electrons; energy change {e[1]-e[0]:.6f}, {e[2]-e[0]:.6f} for flux 0.2, 0.4: ratio {r:.2f} (4 = second order)")
    del S
# ---------- N = 4, path of three sites, one hole: 8 electrons, three bond electrons per bond, random 4-electron singlets
n,B,F=3,[(0,1),(1,2)],[]; S=El(n,B,F,4,8,True).build(); h=S.H(J,U,0,t,[.7,-1.1],rng.uniform(-3,3,(2,3)))
com=max(abs(P@X-X@P).max() for P in S.P for X in S.T); e=low(h,6)
say("N=4 path, true electrons",com<1e-12 and abs(e[0]+2**.5)<1e-8 and abs(e[1])<1e-8 and abs(e[2]-2**.5)<1e-8,f"dim {S.dim}; lowest levels {np.round(e,5)}; one boson on three sites: -1.41421, 0, 1.41421"); del S
# ---------- cube, good space in the basis (bond pattern, holes), written without the map to Z_2 fields; a path round the corners in the face term
n,B,F=grid(2,2,2)
def good(Nh):
    st=[];ix={}
    for c in itertools.combinations(range(n),Nh):
        for s in range(1<<len(B)):
            par=[0 if v in c else 1 for v in range(n)]
            for l,(v,w) in enumerate(B): par[w if s>>l&1 else v]^=1
            if not any(par): ix[(s,c)]=len(st); st.append((s,c))
    return st,ix
w=9; lowd=[]; tight=9
for Nh in (2,4):
    st,ix=good(Nh); D=len(st)
    for k in range(4):
        th=rng.normal(size=len(B))*[.1,.4,1.,3.][k]; b=curl(F,th); R=[];Cc=[];V=[];V0=[]
        def put(j,i,x,y): R.append(j);Cc.append(i);V.append(x);V0.append(y)
        for (s,c),i in ix.items():
            for l,(v,x) in enumerate(B):
                if v in c and x not in c: j=ix[(s^(1<<l),tuple(sorted(set(c)-{v}|{x})))]; put(j,i,-t*np.exp(1j*th[l]),-t); put(i,j,-t*np.exp(-1j*th[l]),-t)
            for p,f in enumerate(F):
                s2=s
                for l,_ in f: s2^=1<<l
                bits=[(s>>l&1)^(x<0) for l,x in f]; cyc=1 if all(bits) else -1 if not any(bits) else 0   # all electrons at the head / tail ends along the face
                put(ix[(s2,c)],i,-K/2*np.exp(-1j*cyc*b[p]),-K/2); put(i,i,K/2,K/2)
        H=sp.csr_matrix((V,(R,Cc)),shape=(D,D)); H0=sp.csr_matrix((V0,(R,Cc)),shape=(D,D)); assert abs(H-H.conj().T).max()<1e-12
        E=low(H,1)[0]; E0=low(H0,1)[0]; bd,e0,mu=bound(n,B,F,Nh,th,0,0); bd-=.5*K/2*sum(b**2)
        w=min(w,E-bd,E-E0); tight=min(tight,(E-e0)/max(1e-9,sum(b**2)))
        st2=[min(eb(n,B,Nh,u*np.exp(1j*th))+sum((K/2)*(1-np.prod([u[l] for l,_ in p])) for p in F) for u in classes(n,B)) if Nh==2 else E][0]; lowd.append(abs(st2-E))
say("cube, electrons turn round the corners",w>-1e-9,f"8 fields, 2 and 4 holes: energy minus bound and minus energy without field >= {w:.4f}")
say("cube, corner paths give the same energy as straight paths",max(lowd)<1e-6,f"difference up to {max(lowd):.4f}",control=True)
# ---------- what must not pass
worst=9; bad=9; frac=9
for _ in range(40):
    th=rng.normal(size=len(B))*.5
    for M in (3,4):
        C=[sum(1<<i for i in c) for c in itertools.combinations(range(n),M)]
        h1=np.zeros((n,n),complex)
        for l,(v,x) in enumerate(B): h1[x,v]-=np.exp(1j*th[l]);h1[v,x]-=np.exp(-1j*th[l])
        h2=np.where(h1!=0,-1.,0.); worst=min(worst,np.linalg.eigvalsh(h1)[:M].sum()-np.linalg.eigvalsh(h2)[:M].sum())
    bd,e0,mu=bound(n,B,F,4,th,0,0,fac=4.); bad=min(bad,min(eb(n,B,4,u*np.exp(1j*th)) for u in classes(n,B))-bd)
say("free electrons (fermionic holes) never gain from a field",worst>-1e-9,f"largest gain {-worst:.4f}",control=True)
say("Lemma 13 with the factor 1 in the place of 1/N^2",bad>-1e-9,f"violated by {-bad:.4f}",control=True)
for L in (8,16,32): print(f"     doping 0, L={L}: E_el does not depend on the field, one flux quantum enters at |H| = pi/L^2 = {np.pi/L**2:.5f} (formula): no bound uniform in L")
g2=1.25663706e-6*(1.602176634e-19)**2*4e-10*.1*1.602176634e-19/(1.054571817e-34)**2; H1=1.054571817e-34/(1.602176634e-19*(4e-10)**2)
print(f"     units: g^2 = {g2:.4e}, hbar/(e a^2) = {H1:.1f} T, mu_0 H_0 = {1e3*.0690*g2/2*H1:.3f} mT for N=2, {1e3*.0690*g2*H1:.3f} mT at a fixed class")
print(f"{'ALL OK' if not FAIL else 'FAILED: '+str(FAIL)}; {time.time()-T0:.0f} s, peak {peak():.0f} MB"); sys.exit(bool(FAIL))
