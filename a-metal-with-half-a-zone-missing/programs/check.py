#!/usr/bin/env python3
# Floating-point test of Theorems 1 to 3, written from the statements only. Model with all its links on the square torus with two sites
# (4 links, 2 plaquettes, 625 link states), and the two-moment model on rings of 3 and 4 sites. Lines "control" must show a violation.
import numpy as np, scipy.sparse as sp, itertools, resource, sys
from scipy.sparse.linalg import eigsh, splu
rng=np.random.default_rng(20270101); bad=0; count=0
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>280: print('stopped: memory',m); sys.exit(3)
    return m
def say(ok,t,control=False):
    global bad,count; count+=1; bad+=(not ok); mem()
    print(('ok   ' if ok else 'BAD  ')+('control, must be violated: ' if control else '')+t,flush=True)
pau=[np.array([[0,1],[1,0]],complex)/2,np.array([[0,-1j],[1j,0]])/2,np.diag([.5,-.5]).astype(complex)]
kr=lambda *a:__import__('functools').reduce(lambda x,y:sp.kron(x,y,'csr'),a); I=lambda n:sp.identity(n,format='csr')
nrm=lambda a:0. if a.nnz==0 else abs(a).max()
# ---------- ends of the links at one site: directions 0=+x 1=-x 2=+y 3=-y, each end empty/up/down
end=[[kr(I(3**e),sp.csr_matrix(np.block([[np.zeros((1,1)),np.zeros((1,2))],[np.zeros((2,1)),p]])),I(3**(3-e))) for p in pau] for e in range(4)]
Etot=[sum(end[e][i] for e in range(4)) for i in range(3)]
def ket(d):  # {end: 0 up / 1 down}
    v=np.zeros(81,complex); v[sum((1+d[e] if e in d else 0)*3**(3-e) for e in range(4))]=1; return v
opp={0:1,1:0,2:3,3:2}; odd=[A for r in (1,3) for A in itertools.combinations(range(4),r)]; V={}
for A in odd:
    if len(A)==1: V[A]=np.array([ket({A[0]:s}) for s in (0,1)]).T
    else:
        b=[e for e in A if opp[e] not in A][0]; a=[e for e in A if e!=b]; c=[]
        for s in (0,1):
            v=ket({a[0]:0,a[1]:1,b:s})-ket({a[0]:1,a[1]:0,b:s}); w=sum((end[a[0]][i]-end[a[1]][i])@(end[b][i]@v) for i in range(3)); c.append(w/np.linalg.norm(w))
        V[A]=np.array(c).T
V={A:sp.csr_matrix(v) for A,v in V.items()}
sd=lambda A,*F:tuple(sorted(set(A)^set(F[0])^set(F[1] if len(F)>1 else ())))
C=sum(v@v.getH() for v in V.values()).tocsr()
def Rf(a,b,sgn=None): return sum((-1 if sgn==A else 1)*V[sd(A,(a,b))]@V[A].getH() for A in odd).tocsr()
R={f:Rf(*f) for f in itertools.combinations(range(4),2)}
e=max([nrm(V[A].getH()@V[B]-(I(2) if A==B else 0*I(2))) for A in odd for B in odd]+[nrm(Etot[i]@V[A]-V[A]@sp.csr_matrix(pau[i])) for i in range(3) for A in odd])
e2=max([nrm(R[f]@R[h]-R[h]@R[f]) for f in R for h in R]+[nrm(R[f]@R[f]-C)+nrm(R[f]-R[f].getH())+max(nrm(R[f]@Etot[i]@C-Etot[i]@C@R[f]) for i in range(3)) for f in R]+[nrm(R[f]@R[h]-sum(V[sd(A,f,h)]@V[A].getH() for A in odd)) for f in R for h in R])
say(e<1e-12 and e2<1e-12 and abs(C.diagonal().sum()-16)<1e-9,'F: isometries orthogonal, one spin 1/2 each, corner flips commute and square to C: %.0e %.0e, rank of C 16'%(e,e2))
def perm(g):  # g: direction -> direction
    r=np.arange(81); d=np.array([(r//3**(3-k))%3 for k in range(4)]); n=sum(d[k]*3**(3-g[k]) for k in range(4)); return sp.csr_matrix((np.ones(81),(n,r)),(81,81))
D4=[g for g in itertools.permutations(range(4)) if all(g[opp[k]]==opp[g[k]] for k in range(4))]
say(len(D4)==8 and max(nrm(perm(g)@V[A]-V[tuple(sorted(g[k] for k in A))]) for g in D4 for A in odd)<1e-12,'F: all 8 symmetries of the square map V_A to V_gA without a sign; V_A real: %.0e'%max(abs(V[A].toarray().imag).max() for A in odd))
Rw=Rf(0,2,sgn=(0,)); say(nrm(Rw@R[(1,3)]-R[(1,3)]@Rw)>.1 or nrm(Rw-Rw.getH())>.1,'one corner flip with a wrong sign: no longer commuting or hermitian',True)
# ---------- links of the torus Z^2 / <(1,1),(1,-1)>: sites A, B; link l = (end of A, end of B)
pairs=[(0,1),(1,0),(2,3),(3,2)]; rows=[]
for st in itertools.product(range(5),repeat=4):
    a=b=0
    for (ea,eb),s in zip(pairs,st):
        if s: a+=(1+(s-1)//2)*3**(3-ea); b+=(1+(s-1)%2)*3**(3-eb)
    rows.append(a*81+b)
P=sp.csr_matrix((np.ones(625),(rows,range(625))),(6561,625)); cut=lambda O:(P.T@O@P).tocsr()
Fa=(R[(0,2)]@R[(1,3)]).tocsr(); Fb=(R[(1,2)]@R[(0,3)]).tocsr(); big=[kr(Fa,Fb),kr(Fb,Fa)]
say(max(nrm(B@P-P@(P.T@(B@P))) for B in big)<1e-12 and max(nrm(kr(c,I(81))@P-P@(P.T@(kr(c,I(81))@P))) for c in (C,(Etot[2]@C).tocsr()))<1e-12,'plaquette terms and C act on the 625 link states')
Bp=[cut(B) for B in big]; CC=[cut(kr(C,I(81))),cut(kr(I(81),C))]; EC=[[cut(kr((Etot[i]@C).tocsr(),I(81))) for i in range(3)],[cut(kr(I(81),(Etot[i]@C).tocsr())) for i in range(3)]]
Ezl=np.real(cut(kr(Etot[2],I(81))+kr(I(81),Etot[2])).diagonal()); sw=np.arange(6561).reshape(81,81).T.reshape(-1); Tl=(P.T@sp.csr_matrix((np.ones(6561),(sw,range(6561))),(6561,6561))@P).tocsr()
# ---------- electrons
def ferm(M):
    n=2*M; c=[]
    for m in range(n):
        r=[x for x in range(1<<n) if x>>m&1]; c.append(sp.csr_matrix(([(-1.)**bin(x&((1<<m)-1)).count('1') for x in r],([x^(1<<m) for x in r],r)),(1<<n,1<<n)))
    return c
class Model:  # M sites, auxiliary space with spins e[x][i] (products E C) of dimension d
    def __init__(s,M,e,d,ez):
        s.M=M; s.c=ferm(M); s.d=d; s.N=np.array([bin(x).count('1') for x in range(4**M)]); s.e=e
        s.S=[[kr(I(2**x),sp.csr_matrix(p),I(2**(M-1-x))) for p in pau] for x in range(M)]
        s.s=[[sum(pau[i][a,b]*s.c[2*x+a].T@s.c[2*x+b] for a in (0,1) for b in (0,1)).tocsr() for i in range(3)] for x in range(M)]
        sz=np.real(sum(s.s[x][2] for x in range(M)).diagonal()); Sz=np.real(sum(s.S[x][2] for x in range(M)).diagonal())
        s.Sz=(sz[:,None,None]+Sz[None,:,None]+ez[None,None,:]).reshape(-1); s.NN=np.repeat(s.N,2**M*d)
    def idx(s,N,m): return np.where((s.NN==N)&(abs(s.Sz-m)<1e-9))[0]
    def cutd(s,el,S,e,ix,iy=None):  # el x S x e restricted, built on the N block only
        iy=ix if iy is None else iy; D=2**s.M*s.d; a=np.unique(ix//D); b=np.unique(iy//D); O=kr(el[a][:,b],S,e)
        pa=np.searchsorted(a,ix//D)*D+ix%D; pb=np.searchsorted(b,iy//D)*D+iy%D; return O[pa][:,pb].tocsr()
    def parts(s,ix):
        J=I(2**s.M); U=I(4**s.M); u=I(s.d); o={}
        o['sS']=[sum(s.cutd(s.s[x][i],s.S[x][i],u,ix) for i in range(3)).real.tocsr() for x in range(s.M)]
        o['sE']=[sum(s.cutd(s.s[x][i],J,s.e[x][i],ix) for i in range(3)).real.tocsr() for x in range(s.M)]
        o['SE']=[sum(s.cutd(U,s.S[x][i],s.e[x][i],ix) for i in range(3)).real.tocsr() for x in range(s.M)]
        o['Y']=[]
        for x in range(s.M):  # -i s.(S x E)
            X=sum(q*s.cutd(s.s[x][i],s.S[x][j],s.e[x][k],ix) for i,j,k,q in ((0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(1,0,2,-1),(2,1,0,-1))); Y=-1j*X; assert nrm(Y.imag)<1e-12; o['Y'].append(Y.real.tocsr())
        n=[(s.c[2*x].T@s.c[2*x],s.c[2*x+1].T@s.c[2*x+1]) for x in range(s.M)]; o['P1']=[s.cutd((a+b-2*a@b).tocsr(),J,u,ix) for a,b in n]; return o
    def W(s,o,th):
        w=I(o['Y'][0].shape[0])
        for Y in o['Y']: w=w@(I(Y.shape[0])+(1-np.cos(th))*(16/3)*Y@Y+(4/np.sqrt(3))*np.sin(th)*Y)
        return w.tocsr()
    def el(s,t,mu,U,ix=None,bonds=None):
        h=sum(-t*(s.c[2*x+a].T@s.c[2*y+a]+s.c[2*y+a].T@s.c[2*x+a]) for x,y in bonds for a in (0,1))+sum(-mu*(s.c[2*x+a].T@s.c[2*x+a]) for x in range(s.M) for a in (0,1))+sum(U*(s.c[2*x].T@s.c[2*x])@(s.c[2*x+1].T@s.c[2*x+1]) for x in range(s.M)); h=h.tocsr()
        return h if ix is None else s.cutd(h,I(2**s.M),I(s.d),ix)
def par(D,J,Jp):
    R=np.sqrt(D*D+J*J+Jp*Jp-D*J-D*Jp-J*Jp); th=np.angle(D-(J+Jp)/2+1j*np.sqrt(3)*(J-Jp)/2)/2; return R,th,R/2+(J+Jp-2*D)/4,np.cos(th)**2,min(D,R,(D+J+Jp+R)/2)
def low(H,k): return np.linalg.eigvalsh(H.toarray())[:k] if H.shape[0]<2000 else np.sort(eigsh(H,k=k,which='SA',ncv=max(4*k,60),tol=1e-11,return_eigenvectors=False,v0=rng.normal(size=H.shape[0])))
full=Model(2,EC,625,Ezl); two=lambda M:Model(M,[[kr(I(2**x),sp.csr_matrix(p),I(2**(M-1-x))) for p in pau] for x in range(M)],2**M,np.real(sum(kr(I(2**x),sp.csr_matrix(pau[2]),I(2**(M-1-x))) for x in range(M)).diagonal()))
red=two(2); bond=[(0,1)]
def link(m,ix,K1,K2): return m.cutd(I(16),I(4),(sum(K1*(I(625)-c) for c in CC)+sum(K2/2*(I(625)-b) for b in Bp)).real.tocsr(),ix)
# ---------- Theorem 1 with all links: N=1 (complete low spectrum) and N=2
for N,m,(J,Jp,D) in ((1,.5,(.9,0,1.)),(1,.5,(-1.3,.7,-.6)),(1,.5,(2.5,-.4,.8)),(2,0,(1.7,0,1.)),(2,0,(-.8,.5,.9))):
    K1,K2=1.1,.63; ix=full.idx(N,m); o=full.parts(ix); T=lambda o:sum(J*a+Jp*b+D*c for a,b,c in zip(o['sS'],o['sE'],o['SE']))
    a1,a2=rng.uniform(-.8,.8,2); ex=lambda m,ix:sum(a1*m.cutd(I(16),(m.S[0][i]@m.S[1][i]).tocsr(),I(m.d),ix)+a2*m.cutd(I(16),I(4),(m.e[0][i]@m.e[1][i]).tocsr(),ix) for i in range(3)).real.tocsr()
    A2=lambda q:np.linalg.eigvalsh((red.el(.45,.1,.8,red.idx(N,q),bond)+T(red.parts(red.idx(N,q)))+ex(red,red.idx(N,q))).toarray())
    H=full.el(.45,.1,.8,ix,bond)+T(o)+ex(full,ix)+link(full,ix,K1,K2); hr=A2(m); E0=min(A2(q)[0] for q in ((.5,1.5) if N==1 else (0,1)))
    thr=E0+min(K1,2*K2)-1e-7; want=np.sort(np.repeat(hr[hr<thr],4)); got=low(H,len(want)+3); g=got[got<thr]
    say(len(g)==len(want) and abs(g-want).max()<1e-7,'Thm 1, ordinary hopping, N=%d, J=%.1f J\'=%.1f Delta=%.1f, exchange S.S %.2f and E.E %.2f, dimension %d: %d levels below E0+min(K1,2K2), four copies'%(N,J,Jp,D,a1,a2,len(ix),len(want)))
# ---------- Theorem 1 for arbitrary Hamiltonians A(c,S,E): each product over sites of 1, E_x^i is lifted to 1, E_x^i C_x
def lift(A,n,ix,normal=True):  # A acts on (rest of dimension n) x E_A x E_B; rest = electrons of one sector x S
    A=A.reshape(n,4,n,4); b=[np.eye(2)]+[2*p for p in pau]; H=0
    for p in range(4):
        for q in range(4):
            O=np.einsum('iajb,ba->ij',A,np.kron(b[p],b[q]))/4
            if abs(O).max()>1e-13: O[abs(O)<1e-14]=0; H=H+sp.kron(sp.csr_matrix(O),(I(625) if p==0 else 2*EC[0][p-1])@(I(625) if q==0 else 2*EC[1][q-1]),'csr')[ix][:,ix]
    return H
def lk(n,K1,K2): return sp.kron(I(n),sum(K1*(I(625)-c) for c in CC)+sum(K2/2*(I(625)-b) for b in Bp),'csr')
def herm(n,a): x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); return a*(x+x.conj().T)/np.sqrt(8*n)
for n,a,rep in ((4,1.,3),(4,4.,3)):   # no electron
    for _ in range(rep):
        A=herm(4*n,a); K1,K2=rng.uniform(.5,1.,2); e0=np.linalg.eigvalsh(A); thr=e0[0]+min(K1,2*K2)-1e-7; want=np.sort(np.repeat(e0[e0<thr],4)); H=lift(A,n,np.arange(625*n))+lk(n,K1,K2)
        got=np.sort(eigsh(H,k=len(want)+3,which='SA',ncv=max(4*len(want),60),tol=1e-11,return_eigenvectors=False,v0=rng.normal(size=H.shape[0])+0j)); g=got[got<thr]
        say(len(g)==len(want) and abs(g-want).max()<1e-7,'Thm 1, random Hermitian A of size %d, norm %.1f: %d levels below the threshold, four copies'%(4*n,abs(e0).max(),len(want)))
EE=sum((EC[0][i]@EC[0][i]+EC[1][i]@EC[1][i]) for i in range(3)); H=sp.kron(I(4),2*EE,'csr')+lk(4,.5,.5); got=np.sort(eigsh(H,k=3,which='SA',return_eigenvectors=False)); say(got[0]<3.-.5,'lift of the constant 2 E.E = 3/2 without the normal form: lowest level %.3f instead of 3'%got[0],True)
H=full.el(.45,.1,.8,ix,bond)+T(o)+link(full,ix,K1,0); got=low(H,12); say(abs(got-got[0]).max()>1e-6 and sum(abs(got-got[0])<1e-7)!=4,'K2 = 0: %d ground states instead of 4'%sum(abs(got-got[0])<1e-7),True)
# ---------- Theorem 2 with all links
t,mu,U=.45,.3,.7; het=full.el(t,mu,U,None,bond).toarray()
def elsec(N,h=het): i=np.where(full.N==N)[0]; return np.linalg.eigh(h[np.ix_(i,i)]),i
Eel=min(elsec(N)[0][0][0] for N in range(5)); phi_N=[N for N in range(5) if abs(elsec(N)[0][0][0]-Eel)<1e-9]; assert phi_N==[2]
def HW(D,J,Jp,ix,th=None,u=None,K1=1.5,K2=.9,dress=True):  # lift of A = W H_el W+ + on-site terms, plus K1 and K2 terms
    N=full.NN[ix[0]]; iy=np.where(red.NN==N)[0]; o=red.parts(iy); R_,t0,u0,Z,g=par(D,J,Jp); w=red.W(o,t0 if th is None else th) if dress else I(len(iy))
    A=w@red.el(t,mu,U,iy,bond)@w.T+sum(J*a+Jp*b+D*c+(u0 if u is None else u)*p for a,b,c,p in zip(o['sS'],o['sE'],o['SE'],o['P1']))
    el=np.where(full.N==N)[0]; H=lift(A.toarray(),4*len(el),np.searchsorted(el,ix//2500)*2500+ix%2500); assert nrm(H.imag)<1e-12; return (H.real+link(full,ix,K1,K2)).tocsr()
i2=full.idx(2,0); i3=full.idx(3,.5); i1=full.idx(1,-.5)
Te=np.zeros((16,16))
for x in range(16):
    md=[k for k in range(4) if x>>k&1]; im=[(k+2)%4 for k in md]; Te[sum(1<<k for k in im),x]=(-1)**sum(im[a]>im[b] for a in range(len(im)) for b in range(a+1,len(im)))
TT=full.cutd(sp.csr_matrix(Te),sp.csr_matrix(np.eye(4)[[0,2,1,3]]),Tl,i2)
for D,J,Jp in ((1.,1.,0.),(1.,-2.,0.),(1.2,4.,0.),(1.,.4,1.3)):
    R_,th,u,Z,g=par(D,J,Jp); H=HW(D,J,Jp,i2); E,v=eigsh(H,k=6,which='SA',ncv=60,tol=1e-12,v0=rng.normal(size=len(i2))); q=np.argsort(E); E=E[q]; v=v[:,q]; G0=v[:,:4]; ex=Eel-1.5*D
    top=min(low(HW(D,J,Jp,i),1)[0] for i in (i1,i3,full.idx(2,1))); elgap=min(elsec(N)[0][0][0] for N in (1,3))-Eel
    say(abs(E[:4]-ex).max()<1e-8 and E[4]>=ex+min(g,1.5,1.8,elsec(2)[0][0][1]-Eel)-1e-8 and top>=ex+min(g,elgap)-1e-8,'Thm 2, Delta=%.1f J=%.1f J\'=%.1f: four ground states at E0(H_el)-3Delta/2, next at +%.4f, g=%.4f, Z=%.4f'%(D,J,Jp,E[4]-ex,g,Z))
    tr=np.sort(np.linalg.eigvalsh(G0.T@(TT@G0))); say(abs(tr-[-1,-1,1,1]).max()<1e-7,'   translation on the four ground states: '+' '.join('%.3f'%x for x in tr))
    psi=G0@rng.normal(size=4); psi/=np.linalg.norm(psi); res=[]; r2=[]; pts=[.31+.2j,-.7+.5j]
    pole=max([0.]+[x-Eel for N in (1,3) for x in elsec(N)[0][0] if x-Eel<g-1e-9]); r=np.sqrt(pole*g); npt=int(np.ceil(28/np.log(g/r))); assert npt<900  # circle between the last free pole below g and g
    circ=[r*np.exp(2j*np.pi*(k+.5)/npt) for k in range(npt)]
    for ii,dag in ((i3,1),(i1,0)):  # adding an up electron, removing an up electron
        cs=[full.cutd((full.c[2*x].T if dag else full.c[2*x]).tocsr(),I(4),I(625),ii,i2)@psi for x in (0,1)]; h=(HW(D,J,Jp,ii)-ex*I(len(ii))).tocsc()
        (ev,evec),a=elsec(3 if dag else 1); (e2_,ev2),b=elsec(2); ce=[((full.c[2*x].T if dag else full.c[2*x]).toarray()[np.ix_(a,b)]@ev2[:,0]) for x in (0,1)]
        gel=lambda z,x,y:sum((ce[x]@evec[:,k])*(evec[:,k]@ce[y])/(z-(ev[k]-Eel)) for k in range(len(ev))); W0=0
        for z in pts+circ:
            sol=splu((z*I(len(ii))-h).tocsc()).solve(cs[1].astype(complex))
            if z in pts: res.append(abs(cs[0]@sol-Z*gel(z,0,1)))
            else: W0+=z*(cs[1]@sol)/len(circ)
        r2.append(abs(W0-Z*sum((ce[1]@evec[:,k])**2 for k in range(len(ev)) if ev[k]-Eel<r)))
    say(max(res)<1e-9,'   Green function: G_AB = Z G_el at two complex energies: error %.0e'%max(res)); say(max(r2)<1e-7,'   weight of G_AA at |omega| < %.3f (last free pole %.3f, g %.3f, %d points) is Z times the free weight: error %.0e'%(r,pole,g,npt,max(r2)))
D,J=1.,1.; R_,th,u,Z,g=par(D,J,0.); ex=Eel-1.5*D
for nm,a in (('angle theta + 0.2',dict(th=th+.2)),('angle with the wrong sign',dict(th=-th)),('hopping not dressed',dict(dress=False)),('without the term u P1',dict(u=0.))):
    e=low(HW(D,J,0.,i2,**a),1)[0]; say(abs(e-ex)>1e-3,nm+': E0 %.5f instead of %.5f'%(e,ex),True)
# ---------- formula for the dressed creation operator, one site
one=two(1); c=[kr(x,I(4)) for x in one.c]; S1=[kr(I(4),sp.csr_matrix(p),I(2)) for p in pau]; E1=[kr(I(8),sp.csr_matrix(p)) for p in pau]; s1=[kr(x,I(4)) for x in one.s[0]]; eps=((0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(1,0,2,-1),(2,1,0,-1))
M=[sum(q*S1[j]@E1[k] for a,j,k,q in eps if a==i) for i in range(3)]; X=sum(s1[i]@M[i] for i in range(3)); err=[]
for th in rng.uniform(-1.5,1.5,5):
    import scipy.linalg as la
    W=sp.csr_matrix(la.expm(-1j*4*th/np.sqrt(3)*X.toarray())); SE=sum(S1[i]@E1[i] for i in range(3)); co=np.cos(th)
    for s in (0,1):
        rhs=0*I(16)
        for r in (0,1):
            nn=c[1-r].T@c[1-r]; Q=((1+co)/2*I(16)+2/3*(1-co)*SE)*(r==s)+sum(2*pau[i][r,s]*((1-co)/3*(I(16)-2*nn)@(S1[i]+E1[i])-2j/np.sqrt(3)*np.sin(th)*M[i]) for i in range(3)); rhs=rhs+c[r].T@Q
        err.append(nrm(W@c[s].T@W.getH()-rhs))
say(max(err)<1e-12,'formula for W c+ W+ with S.E, sigma.(S+E), sigma.(SxE): error %.0e'%max(err))
# ---------- momentum distribution, Theorem 2 (iii), ring of 4 sites, two-moment model; Theorem 3 with ordinary hopping
ring=[(0,1),(1,2),(2,3),(3,0)]; r4=two(4); ek=lambda k:-2*np.cos(np.pi*k/2); mu=-1.
def nk(m,psi,N,q):
    ix=m.idx(N,q); D_=2**m.M*m.d; i,j=np.divmod(ix,D_); A=np.zeros((4**m.M,D_)); A[i,j]=psi; rho=A@A.T; g=np.array([[sum(np.sum((m.c[2*x+a].T@m.c[2*y+a]).multiply(rho)) for a in (0,1)) for y in range(4)] for x in range(4)]); return [np.real(sum(np.exp(1j*np.pi*k*(y-x)/2)*g[x,y] for x in range(4) for y in range(4)))/4 for k in range(4)]
for D,J,Jp in ((1.,1.,0.),(1.,6.,0.),(.8,-1.5,.3)):
    R_,th,u,Z,g=par(D,J,Jp); ix=r4.idx(2,0); o=r4.parts(ix); w=r4.W(o,th); H=w@r4.el(1.,mu,0.,ix,ring)@w.T+sum(J*a+Jp*b+D*c_+u*p for a,b,c_,p in zip(o['sS'],o['sE'],o['SE'],o['P1'])); E,v=eigsh(H,k=2,which='SA',tol=1e-12,v0=rng.normal(size=len(ix))); q=np.argmin(E); p1=sum(v[:,q]@(x@v[:,q]) for x in o['P1']); ss=sum(v[:,q]@(x@v[:,q]) for x in o['sS'])/p1; sS=-.25-(2*J-D-Jp)/(4*R_); n=nk(r4,v[:,q],2,0); want=[2*Z*(ek(k)<mu)+(1-Z)*.5 for k in range(4)]
    say(abs(E[q]-(-2.-3*D))<1e-8 and abs(ss-sS)<1e-7 and np.abs(np.array(n)-want).max()<1e-7,'ring of 4, Delta=%.1f J=%.1f J\'=%.1f: s.S on occupied sites %.4f; n_k = '%(D,J,Jp,ss)+' '.join('%.4f'%x for x in n)+' = 2Z theta + (1-Z)/2, Z=%.4f'%Z)
for D,J,Jp in ((1.,1.,0.),(1.,-2.,0.),(1.,3.,.5)):
    best=(9,)
    for N in range(5):
        ix=r4.idx(N,N%2/2); o=r4.parts(ix); H=r4.el(1.,mu,0.,ix,ring)+sum(J*a+Jp*b+D*c_ for a,b,c_ in zip(o['sS'],o['sE'],o['SE'])); E,v=eigsh(H,k=1,which='SA',tol=1e-10,v0=rng.normal(size=len(ix))); best=min(best,(E[0],N,v[:,0]),key=lambda x:x[0])
    n=nk(r4,best[2],best[1],best[1]%2/2); lhs=sum(abs(ek(k)-mu)*abs(n[k]-2*(ek(k)<mu)) for k in range(4))/4; u=par(D,J,Jp)[2]; say(lhs<=u+1e-9,'Thm 3, ordinary hopping, J=%.1f J\'=%.1f: mean deviation %.4f <= u = %.4f (N=%d)'%(J,Jp,lhs,u,best[1]))
# ---------- E0 <= e(D) on a ring of 3 sites, all subsets, random couplings of both signs
r3=two(3); worst=9
for _ in range(6):
    J,Jp,D=rng.uniform(-2,2,3); N=int(rng.integers(1,6)); ix=r3.idx(N,N%2/2); o=r3.parts(ix); h=r3.el(1.,0,1.,ix,[(0,1),(1,2),(2,0)])
    e=[low(h+sum(J*o['sS'][x]+(x not in Ds)*(Jp*o['sE'][x]+D*o['SE'][x]) for x in range(3)),1)[0] for Ds in itertools.chain(*[itertools.combinations(range(3),r) for r in range(4)])]; worst=min(worst,min(e[1:])-e[0])
say(worst>-1e-9,'E0 <= e(D) for all D, 6 random cases: smallest difference %.4f'%worst)
# ---------- hexagon: s_hex.T for T = 1 and s_hex.S for S = 1/2
def rngT(j2,T2): j,T=j2/2,T2/2; return [(F*(F+1)-j*(j+1)-T*(T+1))/2 for F in np.arange(abs(j-T),j+T+.1)]
r1=[x for j in range(7) for x in rngT(j,2)]; r2=[x for j in range(7) for x in rngT(j,1)]; say((min(r1),max(r1),min(r2),max(r2))==(-4,3,-2,1.5),'hexagon: s.T in [%g, %g], s.S in [%g, %g]'%(min(r1),max(r1),min(r2),max(r2)))
# ---------- larger tori: four classes, translation changes the class exactly if Ly is odd
res=[]
for Lx,Ly in ((4,3),(6,3),(4,5),(4,4),(3,4)):
    n=np.zeros((2,Lx,Ly),int)
    for x in range(Lx):
        for y in range(0,Ly-1): n[1,x,y]=(sum(1 for _ in range(y+1)))%2   # vertical links: degree odd except in the last row
    deg=lambda n:(n[0]+np.roll(n[0],1,0)+n[1]+np.roll(n[1],1,1))%2
    for x in range(Lx-1): n[0,x,Ly-1]=(1-deg(n)[x,Ly-1]+n[0,x,Ly-1])%2
    assert (deg(n)==1).all(); w=lambda n:n[0].sum(1)%2; m=np.roll(n,1,1); res.append(all((w(n)+np.roll(w(n),1))%2==Ly%2) and ((w(m)[0]!=w(n)[0])==(Ly%2==1)))
say(all(res),'tori up to 6 x 3 and 4 x 5: neighbouring cuts differ by (-1)^Ly, translation by one site changes the class exactly if Ly is odd')
print('table, J\'=0, Delta=1:  J, Z, s.S on occupied sites, 2u, g')
for J in (-3,-1,-.5,.5,1,2,4): R_,th,u,Z,g=par(1.,J,0.); print('  %5.1f %.4f %.4f %.4f %.4f'%(J,Z,-.25-(2*J-1)/(4*R_),2*u,g))
say(all(par(1.,J,0.)[4]>.75 and .25<par(1.,J,0.)[3]<=1 for J in np.linspace(-200,200,4001)),'J\'=0: g > 3/4 Delta and 1/4 < Z <= 1 on 4001 values of J between -200 and 200')
print('lines',count,'BAD',bad,'peak MB %.0f'%mem()); sys.exit(bad>0)
