#!/usr/bin/env python3
"""Checks written separately, from the statements of the paper.
Exact parts act with hops on occupation states (dictionary of Gaussian integers, no matrices); the rest is floating point."""
import sys, itertools, resource, numpy as np
bad=[]
def ok(name,cond,extra=""):
    print("PASS" if cond else "FAIL",name,extra); 
    if not cond: bad.append(name)
def fails(name,cond,extra=""): ok("control, must fail: "+name,not cond,extra)
# ---------- states: integer bit mask, orbital 2i = up at i, 2i+1 = down at i, creation operators ordered by orbital
def ann(s,o): return (0,0) if not s>>o&1 else (s&~(1<<o),-1 if bin(s&((1<<o)-1)).count("1")%2 else 1)
def cre(s,o): return (0,0) if s>>o&1 else (s|1<<o,-1 if bin(s&((1<<o)-1)).count("1")%2 else 1)
def add(d,k,v):
    d[k]=d.get(k,0)+v
    if d[k]==0: del d[k]
def T(vec,t):                                   # t[(i,j)] multiplies c*_i c_j (summed over spin), both directions listed
    out={}
    for s,a in vec.items():
        for (i,j),x in t.items():
            for sg in (0,1):
                s1,e1=ann(s,2*j+sg)
                if e1:
                    s2,e2=cre(s1,2*i+sg)
                    if e2: add(out,s2,a*x*e1*e2)
    return out
def single(s,n): return all((s>>2*i&3) in (1,2) for i in range(n))
def spinop(vec,a,i):                            # 2 S^a_i on any state
    out={}
    for s,x in vec.items():
        u,d=s>>2*i&1,s>>(2*i+1)&1
        if u==d: continue
        if a==2: add(out,s,x if u else -x)
        else:
            f=s^(3<<2*i)                        # c*_d c_u or c*_u c_d : neighbouring orbitals, sign +
            add(out,f,x if a==0 else (x*1j if u else x*-1j))
    return out
def dot(vec,i,j):                               # 4 S_i.S_j
    out={}
    for a in range(3):
        for s,x in spinop(spinop(vec,a,j),a,i).items(): add(out,s,x)
    return out
def chi(vec,i,j,k):                             # 8 S_i.(S_j x S_k)
    out={}
    for p in itertools.permutations(range(3)):
        sg=1 if p in ((0,1,2),(1,2,0),(2,0,1)) else -1
        for s,x in spinop(spinop(spinop(vec,p[2],k),p[1],j),p[0],i).items(): add(out,s,sg*x)
    return out
def lin(*terms):
    out={}
    for c,v in terms:
        for s,x in v.items(): add(out,s,c*x)
    return out
n=4; rng=np.random.default_rng(7)
t0={(i,j):int(rng.integers(1,9)) for i in range(n) for j in range(i+1,n)}
def both(t): return {**t,**{(j,i):(x.conjugate() if isinstance(x,complex) else x) for (i,j),x in t.items()}}
half=[s for s in range(4**n) if single(s,n)]
def proj(v): return {s:x for s,x in v.items() if single(s,n)}
print("1. orders two and three, exact, four sites, all pairs coupled")
good2=bad2=good3=True; kappa=0
tr=both(t0); z=complex(0,1)
for s in half:
    v={s:1}; w=proj(T(T(v,tr),tr))
    lhs=lin((-1,w)); rhs=lin(*[(x*x,lin((1,dot(v,i,j)),(-1,v))) for (i,j),x in t0.items()])        # sum 4t^2(S.S-1/4)= t^2(4S.S-1)
    good2&=lhs==rhs; good2&=proj(T(v,tr))=={}
ok("P T P = 0, -P T T P = sum 4 t^2 (S.S - 1/4) on all 16 states",good2)
def third(tt,v):
    a=T(v,tt); a={s:x for s,x in a.items() if not single(s,n)}; b=T(a,tt); b={s:x for s,x in b.items() if not single(s,n)}; return proj(T(b,tt))
c3=c3w=True; zero=True
tc=dict(t0); tc[(0,1)]=t0[(0,1)]*z                                                                   # phase i, that is phi = 90 degrees, in front of c*_0 c_1
for s in half:
    v={s:1}; zero&=third(tr,v)=={}
    lhs=third(both(tc),v)
    rhs=lin(*[(-3*t0[(0,1)]*t0[(1,k)]*t0[(0,k)],chi(v,0,1,k)) for k in (2,3)])                      # -24 sin(phi) ttt S.(SxS) = -3 ttt (8 S.(SxS))
    c3&=lhs==rhs; c3w&=lhs==lin((-1,rhs))
ok("order three vanishes for real hopping",zero); ok("order three = -24 sin(phi) sum_k t12 t2k tk1 S1.(S2xSk)",c3); fails("other sign of order three",c3w)
def hop1(v,i,j): return T(v,{(i,j):1})
def swap(v,i,j): return lin((.5,v),(.5,dot(v,i,j)))
def turn(v):                                                                                         # |s1 s2 s3> -> |s2 s3 s1>
    out={}
    for s,x in v.items(): a,b,c=s&3,s>>2&3,s>>4&3; add(out,(s&~63)|b|c<<2|a<<4,x)
    return out
idt=True
for s in half:
    v={s:1}; z3=turn(v)
    idt&=proj(hop1(hop1(hop1(v,0,1),1,2),2,0))==lin((-1,swap(v,1,2)),(1,z3)); idt&=proj(hop1(hop1(hop1(v,0,1),2,0),1,2))==lin((1,v),(-1,swap(v,0,1)),(-1,swap(v,1,2)),(1,z3))
    tot=lin(*[(1,proj(hop1(hop1(hop1(v,*o[2]),*o[1]),*o[0]))) for o in itertools.permutations(((0,1),(1,2),(2,0)))]); idt&=tot==lin((1.5j,chi(v,0,1,2)))
ok("the two products of three hops and the sum of the six orders, 12 i S1.(S2xS3)",idt)
# direction of the current: d n_j/dt = i[H,n_j] against i t (c*_i c_j - c*_j c_i)
s=0b00000110; v={s:1}                                                                               # site 0 down, site 1 up
t01={(0,1):1,(1,0):1}; N1=lambda v:{s:x*((s>>2&1)+(s>>3&1)) for s,x in v.items() if (s>>2&1)+(s>>3&1)}
cur=True
for s in range(16):
    v={s:1}; a=lin((1j,T(N1(v),t01)),(-1j,N1(T(v,t01)))); b=lin((1j,T(v,{(0,1):1})),(-1j,T(v,{(1,0):1}))); cur&=a==b
ok("i t (c*_i c_j - c*_j c_i) = i[H,n_j]: electrons that arrive at j",cur)
# ---------- dense blocks
def block(n,nu,nd):
    b=[s for s in range(4**n) if sum(s>>2*i&1 for i in range(n))==nu and sum(s>>(2*i+1)&1 for i in range(n))==nd]; return b,{s:k for k,s in enumerate(b)}
def mat(f,b,ix):
    M=np.zeros((len(b),len(b)),complex)
    for s in b:
        for r,x in f({s:1}).items(): M[ix[r],ix[s]]+=x
    return M
class Sys:
    def __init__(S,n,nu,nd,pairs):
        S.n=n; S.pairs=pairs; S.b,S.ix=block(n,nu,nd)
        S.h={p:mat(lambda v:T(v,{p:1}),S.b,S.ix) for p in pairs}
        S.K=np.array([sum((s>>2*i&3) in (0,3) for i in range(n))/2 for s in S.b])
    def H(S,t,U): return U*np.diag(S.K)+sum(t[p]*S.h[p]+np.conj(t[p])*S.h[p].conj().T for p in S.pairs)
    def J(S,t,p): return 1j*t[p]*S.h[p]-1j*np.conj(t[p])*S.h[p].conj().T
    def X(S,i,j,k): return mat(lambda v:chi(v,i,j,k),S.b,S.ix)/8
print("2. one triangle with equal hopping: current in a state of one chirality (floating point)")
tri=[(0,1),(1,2),(0,2)]; S3=Sys(3,2,1,tri); X=S3.X(0,1,2); t={p:1. for p in tri}
for U in (20.,80.,320.):
    e,V=np.linalg.eigh(S3.H(t,U)); W=V[:,:2]; x,q=np.linalg.eigh(W.conj().T@X@W); psi=W@q[:,1]; m=(psi.conj()@X@psi).real
    j=[(psi.conj()@S3.J(t,p)@psi).real for p in tri]; r=j[0]/(-24*m/U**2)
    print("   U=%g  <chi>=%.5f  J12,J23,J13 = %.3e %.3e %.3e  ratio to -24 t^3 chi/U^2: %.5f"%(U,m,*j,r))
ok("ratio tends to 1, J12 = J23 = -J13",abs(r-1)<1e-3 and abs(j[0]-j[1])<1e-10 and abs(j[0]+j[2])<1e-10); ok("largest chirality sqrt3/4",abs(m-3**.5/4)<1e-3)
print("   so a single triangle: |J| = 6 sqrt3 t^3/(hbar U^2) = %.3f t^3/(hbar U^2)"%(24*3**.5/4))
print("3. must not pass: a triangle with equal hoppings only, no gadget")
U=40.; A=S3.H({(0,1):1.,(1,2):0.,(0,2):0.},U)                                                       # a real local operator: one bond
e,V=np.linalg.eigh(S3.H(t,U)); W=V[:,:2]; x,q=np.linalg.eigh(W.conj().T@X@W); W=W@q; off=abs(W[:,0].conj()@A@W[:,1])
fails("a real one-bond operator has no element between the two chiralities of a bare triangle",off*U<1e-3,"U*|element| = %.3f"%(off*U))
t2=dict(t); t2[(0,1)]=1.05; e2=np.linalg.eigvalsh(S3.H(t2,U)); fails("the pair of a bare triangle stays degenerate when one hopping is 5 per cent larger",(e2[1]-e2[0])*U<1e-3,"U*splitting = %.3f"%((e2[1]-e2[0])*U))
sx,sy,sz=np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)
def ps(w):
    M=np.eye(1)
    for a in w: M=np.kron(M,{'1':np.eye(2),'X':sx,'Y':sy,'Z':sz}[a])
    return M
nq=5; plus=np.array([1,1j])/2**.5; vp=np.array([1.])
for _ in range(nq): vp=np.kron(vp,plus)
vm=vp.conj(); okr=True; odd=False; full=0
for w in itertools.product('1XYZ',repeat=nq):
    wt=sum(a!='1' for a in w); ny=sum(a=='Y' for a in w); M=ps(w); a,b,c=vp.conj()@M@vp,vm.conj()@M@vm,vp.conj()@M@vm
    if wt<nq: okr&=abs(c)<1e-12 and (abs(a-b)<1e-12 if ny%2==0 else abs(a+b)<1e-12)
    else: full=max(full,abs(c))
ok("with orientation qubits (five in a ring): every real string shorter than the ring has one number in both vacua and no element between them",okr); ok("only strings of full length connect the two",full>.99)
print("4. must not pass: half filling on a bipartite lattice (Lieb 1989)")
bp=[(i,j) for i in (0,1,2) for j in (3,4,5)]; S6=Sys(6,3,3,bp); mx=0; gap=9
for _ in range(4):
    tb={p:float(rng.uniform(.3,1.5)) for p in bp}; U=30.; e,V=np.linalg.eigh(S6.H(tb,U)); psi=V[:,0]; gap=min(gap,(e[1]-e[0])*U)
    mx=max(mx,max(abs(psi.conj()@S6.X(*c)@psi) for c in ((0,1,2),(0,1,3),(0,3,4),(1,4,5),(0,3,5))),max(abs(psi.conj()@S6.J(tb,p)@psi) for p in bp))
fails("a second low state or a chirality or a current on bipartite K(3,3)",gap<.05 or mx>1e-9,"smallest U*(E1-E0)=%.3f, largest chirality or current %.1e"%(gap,mx))
del S6
print("5. must not pass: a target that is not invariant under conjugation")
four=[(i,j) for i in range(4) for j in range(i+1,4)]; S4=Sys(4,2,2,four); hs=[k for k,x in enumerate(S4.K) if x==0]
def eff(t,U):                                                                                         # exact effective Hamiltonian on the 6 states with one electron per site (canonical)
    e,V=np.linalg.eigh(S4.H(t,U)); k=len(hs); Om=V[:,:k]; B=Om[hs,:]; u,s,vh=np.linalg.svd(B); R=u@vh; return R@np.diag(e[:k])@R.conj().T
X4=[S4.X(*c)[np.ix_(hs,hs)] for c in ((0,1,2),(0,1,3),(0,2,3),(1,2,3))]
tt={p:float(rng.uniform(.5,1.5)) for p in four}; h=eff(tt,12.); ph=dict(tt); ph[(0,1)]=tt[(0,1)]*np.exp(.5j); hc=eff(ph,12.)
ok("real hopping: the whole effective Hamiltonian (all orders, U=12) is real and has no chirality part",abs(h.imag).max()<1e-10 and max(abs(np.trace(h@x)) for x in X4)<1e-10)
fails("real hopping reaches what complex hopping reaches: chirality part zero for a flux",max(abs(np.trace(hc@x)) for x in X4)<1e-4,"%.4f"%max(abs(np.trace(hc@x)) for x in X4))
print("6. Lemma 7 on four sites: b (S1.S3 - S2.S4) makes a current; electrons against the formula")
def sq(J): return {p:J.get(p,1.)**.5/2 for p in four}
for U in (20.,80.):
    r=[]
    for b in (.3,-.3,0.):
        t=sq({(0,2):1+b,(1,3):1-b}); e,V=np.linalg.eigh(S4.H(t,U)); W=V[:,:2]; X=S4.X(0,1,2); x,q=np.linalg.eigh(W.conj().T@X@W); psi=W@q[:,1]
        J=(psi.conj()@S4.J(t,(0,1))@psi).real; f=-24/U**2*t[(0,1)]*(t[(1,2)]*t[(0,2)]-t[(1,3)]*t[(0,3)])*x[1]; r.append((J,f))
    print("   U=%g"%U," ".join("J=%.4e formula %.4e"%a for a in r))
ok("sign follows b, size follows the formula, zero for b=0",abs(r[0][0]/r[0][1]-1)<.01 and abs(r[1][0]/r[1][1]-1)<.01 and r[0][0]*r[1][0]<0 and abs(r[2][0])<1e-12)
print("7. other electron numbers, whole Fock space of five sites with random real hoppings")
pr=[(i,j) for i in range(5) for j in range(i+1,5)]; t5={p:float(rng.uniform(0,1)) for p in pr}; A=np.zeros((5,5)); 
for (i,j),x in t5.items(): A[i,j]=A[j,i]=x
Wn=np.abs(np.linalg.eigvalsh(A)).max(); E={}
for N in range(11):
    nu=(N+1)//2; S=Sys(5,nu,N-nu,pr); Hs=[S.H(t5,U) for U in (20.,40.,80.)]; E[N]=[np.linalg.eigvalsh(h)[0] for h in Hs]; del S,Hs
sl=[[E[5+M][k]-E[5][k]-abs(M)*U/2 for M in range(-5,6) if M] for k,U in enumerate((20.,40.,80.))]
print("   E(N0+M)-E0-|M|U/2, smallest at U=20,40,80:",np.round([min(x) for x in sl],3)," norm of the hopping matrix W=%.3f"%Wn)
ok("bounded in U",abs(min(sl[2])-min(sl[1]))<.1)
gr=all(E[5+M][k]-E[5][k]>=abs(M)*((U/2-Wn)**2-2*Wn**2)**.5-1e-9 for k,U in enumerate((20.,40.,80.)) for M in range(-5,6))
ok("the bound |M| sqrt((U/2-W)^2-2W^2) quoted from arXiv 2612.19847 holds here",gr)
print("8. one defect alone: sign fields on a 3x3 torus, all 2^18")
L=3; cnt={}
m=np.arange(2**18); bit=lambda k:(m>>k&1); hx=lambda x,y:x%L+L*(y%L); vy=lambda x,y:9+x%L+L*(y%L)
fl=sum((bit(hx(x,y))^bit(hx(x,y+1))^bit(vy(x,y))^bit(vy(x+1,y)))<<(x+L*y) for x in range(L) for y in range(L)); pat=np.unique(fl)
def viol(F): return np.array([bin(int(p)^F).count("1") for p in pat])
v1,v2=viol(1),viol(3); ok("the number of fluxes is always even",all(bin(int(p)).count("1")%2==0 for p in pat))
fails("one pinned defect has one lowest flux pattern",(v1==v1.min()).sum()==1,"lowest patterns %d, violated labels %d"%((v1==v1.min()).sum(),v1.min())); ok("two pinned defects: one lowest pattern, no violated label",(v2==v2.min()).sum()==1 and v2.min()==0)
print("9. a closed path of real hoppings with an exactly degenerate pair, four sites: phases of the two chiralities")
def degen(a,b,c,U):                                                                                   # J's in opposite pairs; the sums of two pairs are tuned until the pair is degenerate
    d=np.zeros(2)
    def split(d):
        J={(0,1):1+a+d[0],(2,3):1-a,(0,2):1+b+d[1],(1,3):1-b,(0,3):1+c,(1,2):1-c}; e,V=np.linalg.eigh(S4.H(sq(J),U).real); return e,V
    def g(d):                                                                                         # 2x2 block in a fixed real frame, traceless part
        e,V=split(d); W=V[:,:2]; M=W@W.T@frame; u,s,vh=np.linalg.svd(M,full_matrices=False); F=u@vh; h=F.T@(W@np.diag(e[:2])@W.T)@F; return np.array([h[0,0]-h[1,1],2*h[0,1]])*U
    for _ in range(8):
        f=g(d); 
        if abs(f).max()<1e-11: break
        Jm=np.array([(g(d+1e-5*np.eye(2)[k])-g(d-1e-5*np.eye(2)[k]))/2e-5 for k in range(2)]).T; d=d-np.linalg.solve(Jm,f)
    return split(d)[1][:,:2],abs(g(d)).max()
ph=[]
for U in (6.,12.,24.):
    frame=np.linalg.eigh(S4.H(sq({}),U).real)[1][:,:2]; res=0; n=400
    def loop(path):
        global res
        fr=[]
        for s in np.arange(n)*2*np.pi/n: W,r=degen(*path(s),U); fr.append(W); res=max(res,r)
        M=np.eye(2)
        for k in range(1,n+1): M=(fr[k%n].T@fr[k-1])@M
        u,_,vh=np.linalg.svd(M); M=u@vh; X=S4.X(0,1,2); x,q=np.linalg.eigh(fr[0].T@X@fr[0]); D=q.conj().T@M@q; return np.angle(D[0,0]),np.angle(D[1,1]),abs(D[0,1])
    f=lambda s:(.45+.35*np.cos(s),.15+.5*np.sin(s),-.3+.4*np.cos(s+1))                               # no symmetry
    p=loop(f); rev=loop(lambda s:f(-s)); bk=loop(lambda s:f(1.2*np.sin(s)))
    print("   U=%g phases %+.4e %+.4e, mixed %.0e; reversed %+.4e; there and back %+.1e; U*splitting left %.0e"%(U,*p,rev[0],bk[0],res)); ph.append((p,rev,bk))
ok("opposite phases, no mixing of the chiralities, reversed with the path",all(abs(p[0]+p[1])<1e-10 and p[2]<1e-9 and abs(p[0]+r[0])<1e-3*abs(p[0]) for p,r,b in ph)); ok("not zero: larger than 1e-6 at U=6, at every U more than 100 times the phase of a path there and back",abs(ph[0][0][0])>1e-6 and all(abs(p[0])>100*abs(b[0]) for p,r,b in ph))
fails("a path there and back gives a phase (more than 1e-4 of the phase of the loop)",abs(ph[0][2][0])>1e-4*abs(ph[0][0][0]))
print("10. the soluble target on the star lattice: walls and single wrong triangles cost energy (free fermions, floating point)")
def star(L,chi,x=1.):
    N=6*L*L; A=np.zeros((N,N)); ix=lambda a,b,s:6*((a%L)*L+b%L)+s
    for a in range(L):
        for b in range(L):
            for tr in (0,1):
                c=chi(a,b,tr)
                for k in range(3): i,j=ix(a,b,3*tr+k),ix(a,b,3*tr+(k+1)%3); A[i,j]+=c; A[j,i]-=c
            for k,(da,db) in enumerate(((0,0),(-1,0),(0,-1))): i,j=ix(a,b,k),ix(a+da,b+db,3+k); A[i,j]+=x; A[j,i]-=x
    w=np.linalg.eigvalsh(1j*A); return -1.5*np.abs(w).sum(),np.sort(np.abs(w))[0]                  # three flavours, H = i sum A c c with c^2=1
def links(L,chi,lk,x=1.):                                                                            # lk: signs of the 3 L^2 bonds between triangles
    N=6*L*L; A=np.zeros((N,N)); ix=lambda a,b,s:6*((a%L)*L+b%L)+s
    for a in range(L):
        for b in range(L):
            for tr in (0,1):
                for k in range(3): i,j=ix(a,b,3*tr+k),ix(a,b,3*tr+(k+1)%3); A[i,j]+=chi[a,b,tr]; A[j,i]-=chi[a,b,tr]
            for k,(da,db) in enumerate(((0,0),(-1,0),(0,-1))): i,j=ix(a,b,k),ix(a+da,b+db,3+k); A[i,j]+=x*lk[a,b,k]; A[j,i]-=x*lk[a,b,k]
    return A
def en(A): w=np.abs(np.linalg.eigvalsh(1j*A)); return -1.5*w.sum()
def best(L,chi,tries):                                                                                # lowest energy found over the link signs: start from four holonomies, then flips that lower the energy
    e0=9e9
    for hol in range(4):
        lk=np.ones((L,L,3)); lk[0,:,1]*=-1 if hol&1 else 1; lk[:,0,2]*=-1 if hol&2 else 1; A=links(L,chi,lk); e=en(A); go=True
        while go and tries:
            go=False; w,V=np.linalg.eigh(1j*A); D=1.5*(V*np.sign(w))@V.conj().T                       # first-order change of the energy for each flip, then exact values for the best candidates
            c=[]
            for a in range(L):
                for b in range(L):
                    for k,(da,db) in enumerate(((0,0),(-1,0),(0,-1))): i,j=6*(a*L+b)+k,6*((a+da)%L*L+(b+db)%L)+3+k; c.append(((2*A[i,j]*2*(1j*D[j,i]).real),i,j))
            c.sort()
            for _,i,j in c[:tries]:
                A[i,j]*=-1; A[j,i]*=-1; e1=en(A)
                if e1<e-1e-9: e=e1; go=True; break
                A[i,j]*=-1; A[j,i]*=-1
        e0=min(e0,e)
    return e0
tab=[]
for L in (4,6):
    up=np.ones((L,L,2)); E0=best(L,up,12); oth=best(L,-up,0); stag=up.copy(); stag[:,:,1]=-1; one=up.copy(); one[0,0,0]=-1; st=up.copy(); st[:L//2]=-1; r1=up.copy(); r1[0]=-1
    rd=min(best(L,np.where(rng.random((L,L,2))<.5,1.,-1.),12) for _ in range(4 if L==4 else 1))
    v=[best(L,c,12)-E0 for c in (one,r1,st,stag)]+[rd-E0]; tab.append(v)
    print("   L=%d: other chirality %+.1e; lowest energy found above it: one wrong triangle %.3f, one row %.3f, half the torus %.3f, staggered %.3f, random patterns %.3f"%(L,oth-E0,*v))
ok("every mixed pattern of chirality costs energy",min(min(v) for v in tab)>.1 and abs(oth-E0)<1e-9)
fails("half the torus with the other chirality costs less than one wrong triangle",any(v[2]<v[0] for v in tab))
print("11. sites per cell in Theorem B, counted again from the definitions (estimate)")
G={1:('X','X',1),2:('X','Y',1),3:('X','Z',1),4:('Y','1',1),5:('Z','1',1)}; mul={('X','Y'):('Z',1j),('Y','X'):('Z',-1j),('Y','Z'):('X',1j),('Z','Y'):('X',-1j),('Z','X'):('Y',1j),('X','Z'):('Y',-1j)}
def m1(a,b): return ('1',1) if a==b else (b,1) if a=='1' else (a,1) if b=='1' else mul[a,b]
def mm(p,q): a,c=m1(p[0],q[0]); b,d=m1(p[1],q[1]); return (a,b,p[2]*q[2]*c*d)
pair=lambda a,b: mm(G[a],G[b]); Ar=[G[1],pair(1,5)]; Al=[G[2],pair(2,5)]; Au=[G[3]]; Ad=[pair(4,5)]
strs=[G[5][0]]+[p[0]+p[1]+q[0]+q[1] for p in Ar for q in Al]+[p[0]+p[1]+q[0]+q[1] for p in Au for q in Ad]+[p[0]+p[1] for p in Ar+Au]
def plaq(ps):                                                                                         # W_p: at each corner the product of the two bond factors that meet there
    d={}
    for dx,dy in ps:
        for (x,y),(a,b) in {(0,0):(1,3),(1,0):(2,3),(1,1):(2,4),(0,1):(1,4)}.items(): q=pair(a,b); k=(x+dx,y+dy); d[k]=mm(d[k],q) if k in d else q
    return ''.join(a+b for a,b,_ in d.values())
strs+=[plaq([(0,0)]),plaq([(0,0),(1,0)]),plaq([(0,0),(0,1)])]; strs=[s.replace('1','') for s in strs]; strs=[s+'Y'*(s.count('Y')%2) for s in strs]+['YY','YY']
q=3
for s in strs:
    y=s.count('Y'); r=len(s)-y; Ls=[y+(r+1)//2+1,y+r//2+1] if y else [len(s)]
    q+=2*((1 if y else 0)+sum(2**(l+l%2-2) for l in Ls if l>2))                                       # two gadgets for each string, so that no coefficient passes zero
print("   %d strings, longest after the first round %d letters, %d qubits, %d sites"%(len(strs),max(len(s) for s in strs),q,4*q)); ok("the count of the paper (2396) is found again",4*q==2396)
mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20; print("peak %.0f MB"%mb); ok("memory below 280 MB",mb<280)
print("RESULT:","all passed" if not bad else "FAILED "+"; ".join(bad)); sys.exit(bool(bad))
