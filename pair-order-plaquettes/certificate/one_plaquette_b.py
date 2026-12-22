"""CERTIFICATE FOR ONE PLAQUETTE (Table 2, facts (F1), (F2), (F3), (F4), (F5)), PROGRAM B.   usage: python3 one_plaquette_b.py U_num U_den [noflux|equal]
No code is shared with one_plaquette_a.py.  Electrons on eight sites, no particle-hole map inside the computation: plaquette 1 (sites 0-3) has chemical potential mu0, plaquette 2
(sites 4-7) has U-mu0 if it belongs to the neighbouring block, mu0 if it belongs to the same block.  The hopping signs are those of the electrons.
Determinant = pair of 8-bit masks (up, down); hoppings are Kronecker products of one-spin matrices.  Spectrum: characteristic polynomials over the rationals with certified roots.
Second order: conjugate gradients on the matrix array, residual in exact integers.  Controls that must be refused: noflux, equal (see program A)."""
import sys, itertools, numpy as np, mpmath as mp, flint
from fractions import Fraction as Q
mp.mp.dps=50; U=Q(int(sys.argv[1]),int(sys.argv[2])); mode=sys.argv[3] if len(sys.argv)>3 else ''; assert (2*U).denominator==1
def out(s): print("REFUSED:",s); print("RESULT B REFUSED"); sys.exit(1)
assert mode in ('','noflux','equal'); f=-1 if mode!='noflux' else 1; mir=mode!='equal'
ring=[(0,1),(1,2),(2,3),(3,0)]; Cin=[(1,4,1),(2,7,1)]; Cve=[(0,4,1),(1,5,f),(2,6,1),(3,7,f)]
msk=lambda ns,n:[sum(1<<i for i in c) for c in itertools.combinations(range(ns),n)]
def one(ns,n,bonds):                         # one-spin hopping matrix  -sum w(c+_a c_b + h.c.), integers, mode order 0<1<2...
    B=msk(ns,n); ix={s:i for i,s in enumerate(B)}; M=np.zeros((len(B),)*2,dtype=np.int64)
    for j,s in enumerate(B):
        for a,b,w in bonds:
            for p,q in ((a,b),(b,a)):
                if s>>q&1 and not s>>p&1:
                    lo,hi=min(p,q),max(p,q); sg=(-1)**bin(s>>(lo+1)&((1<<(hi-lo-1))-1)).count('1'); M[ix[s^(1<<q)^(1<<p)],j]-=w*sg
    return M
occ=lambda ns,nu,nd,S:np.array([[bin(a&b&S).count('1') for b in msk(ns,nd)] for a in msk(ns,nu)])
# ---- spectrum of one plaquette by characteristic polynomials over Q (H is spin independent: sectors nu<=nd suffice)
lev=[]; r4=[(a,b,1) for a,b in ring]
for nu in range(5):
    for nd in range(nu,5):
        a,b=one(4,nu,r4),one(4,nd,r4); H=np.kron(a,np.eye(len(b),dtype=int))+np.kron(np.eye(len(a),dtype=int),b); D=occ(4,nu,nd,15).ravel(); n=len(D)
        P=flint.fmpz_mat(n,n,[int(2*H[i,j])+(int(2*U)*int(D[i]) if i==j else 0) for i in range(n) for j in range(n)]).charpoly()
        for z,m in P.complex_roots(): assert abs(float(z.imag))<1e-9; lev.append((float(z.real)/2,m*(1 if nu==nd else 2),nu+nd))
assert sum(l[1] for l in lev)==256; low=lambda N:min(l[0] for l in lev if l[2]==N); mu=(low(4)-low(2))/2; e1=low(4)-4*mu; mub=float(U)-mu; e2=low(4)-4*mub
s1=sorted((l[0]-mu*l[2]-e1,l[2],l[1]) for l in lev); s2=sorted((l[0]-mub*l[2]-e2,l[2],l[1]) for l in lev)
if [x[1:] for x in s1[:2]] not in ([(2,1),(4,1)],[(4,1),(2,1)]) or s1[1][0]>1e-8 or s1[2][0]<1e-6: out("plaquette 1 ground space %s"%s1[:3])
if [x[1:] for x in s2[:2]] not in ([(4,1),(6,1)],[(6,1),(4,1)]) or s2[1][0]>1e-8 or s2[2][0]<1e-6: out("plaquette 2 ground space %s"%s2[:3])
g=min(s1[2][0],s2[2][0])*0.999; print("B: U=%s mu0=%.9f gap %.7f; kernels {2,4} and {4,6} electrons, 256 levels counted for each plaquette"%(U,mu,g/0.999))
# ---- plaquette vectors as (up,down) arrays, 50 digits.  Full determinant convention: all up modes before all down modes.
def gs(n):
    a,b=one(4,n,r4),one(4,n,r4); D=occ(4,n,n,15); H=np.kron(a,np.eye(len(b)))+np.kron(np.eye(len(a)),b)+float(U)*np.diag(D.ravel()); w,v=np.linalg.eigh(H); N=len(w)
    M=mp.matrix(N,N)
    for i in range(N):
        for j in range(N): M[i,j]=mp.mpf(int(round(H[i,j]))) if i!=j else mp.mpf(U.numerator)/U.denominator*int(D.ravel()[i])
    x=mp.matrix([mp.mpf(t) for t in v[:,0]]); A=M-(mp.mpf(w[0])-mp.mpf(10)**-7)*mp.eye(N)
    for _ in range(6): x=mp.lu_solve(A,x); x/=mp.norm(x)
    e=(x.T*(M*x))[0]; assert mp.norm(M*x-e*x)<mp.mpf(10)**-30; return np.array([[x[i*len(b)+j] for j in range(len(b))] for i in range(len(a))],dtype=object),e
v={2:gs(1),4:gs(2)}; mu_=(v[4][1]-v[2][1])/2; e1_=v[4][1]-4*mu_; U_=mp.mpf(U.numerator)/U.denominator; mub_=U_-mu_; e2_=v[4][1]-4*mub_; vec={n:x for n,(x,_) in v.items()}
full={}                                       # full vectors on the 8 modes (up mask, down mask) -> amplitude
for n in (2,4): full[n]={(a,b):vec[n][i,j] for i,a in enumerate(msk(4,n//2)) for j,b in enumerate(msk(4,n//2))}
def act(psi,q,dag):                           # mode q=0..3 up, 4..7 down; order up then down
    r={}
    for (a,b),x in psi.items():
        w=a|b<<4
        if (w>>q&1)==(1 if dag else 0): continue
        s=(-1)**bin(w&((1<<q)-1)).count('1'); w^=1<<q; k=(w&15,w>>4); r[k]=r.get(k,0)+s*x
    return r
def ph(psi):                                  # c_{js} -> e_j c+_{js}, |0> -> |full>
    r={}
    for (a,b),x in psi.items():
        w=a|b<<4; t={(15,15):x}
        for q in reversed(range(8)):
            if w>>q&1: t={k:y*(-1)**(q%4) for k,y in act(t,q,False).items()}
        for k,y in t.items(): r[k]=r.get(k,0)+y
    return r
mv={6:ph(full[2]),4:ph(full[4])}
def arr(p,n): return np.array([[p.get((a,b),mp.mpf(0)) for b in msk(4,n)] for a in msk(4,n)],dtype=object)
mirror={n:arr(mv[n],n//2) for n in (4,6)}
def pair(psi):                                # D = sum s_ij (c_jd c_iu + c_id c_ju)
    r={}
    for (i,j),s in zip(ring,(1,-1,1,-1)):
        for a,b in ((i,j+4),(j,i+4)):
            for k,x in act(act(psi,a,False),b,False).items(): r[k]=r.get(k,0)+s*x
    return r
def rotation(psi):                            # <psi|R|psi> for the quarter turn i -> i+1
    r=mp.mpf(0); im=lambda m:[(q+1)%4 for q in range(4) if m>>q&1]; sg=lambda l:(-1)**sum(x>y for i,x in enumerate(l) for y in l[i+1:])
    for (a,b),x in psi.items(): r+=x*sg(im(a))*sg(im(b))*psi[sum(1<<q for q in im(a)),sum(1<<q for q in im(b))]
    return r
print("B: quarter turn: <2|R|2>=%s, <4|R|4>=%s"%tuple(mp.nstr(rotation(full[n]),12) for n in (2,4))); assert abs(rotation(full[2])-1)<1e-20 and abs(rotation(full[4])+1)<1e-20
dot=lambda p,q:sum(x*q.get(k,0) for k,x in p.items())
w1=dot(full[2],pair(full[4])); w2=dot(mv[4],pair(mv[6])); print("B: w=<2|D|4>=%s   particle-hole image <4'|D|6>=%s (must be equal)"%(mp.nstr(w1,12),mp.nstr(w2,12))); assert abs(w1-w2)<1e-25
# ---- eight sites
SC=60; one_=1<<SC; toint=np.vectorize(lambda x:int(mp.nint(mp.mpf(x)*one_)),otypes=[object])
class Sec:
    def __init__(o,nu,nd,second):
        ub,eb=(mub_,e2_) if second else (mu_,e1_); o.nu,o.nd=nu,nd; o.Bu,o.Bd=msk(8,nu),msk(8,nd); all4=r4+[(a+4,b+4,w) for a,b,w in r4]
        o.ku,o.kd=one(8,nu,all4),one(8,nd,all4); o.doc=occ(8,nu,nd,255); n1=np.array([[bin(a&15).count('1')+bin(b&15).count('1') for b in o.Bd] for a in o.Bu]); n2=nu+nd-n1
        o.par=n1%2; mi=[int(mp.nint(t*one_)) for t in (mu_,ub,e1_+eb)]; o.Dint=(int(2*U)*o.doc.astype(object))*(one_//2)-mi[0]*n1.astype(object)-mi[1]*n2.astype(object)-mi[2]
        o.Df=float(U)*o.doc-float(mu_)*n1-float(ub)*n2-float(e1_+eb)
    def T(o,x,con): a,b=one(8,o.nu,con).astype(object),one(8,o.nd,con).astype(object); return a.dot(x)+x.dot(b.T)
    def K(o,x): return o.ku@x+x@o.kd.T+o.Df*x
    def prod(o,p,q):                          # |p>|q>, modes of plaquette 1 before those of plaquette 2 for each spin: sign (-1)^(d1 u2)
        r=np.zeros(o.doc.shape,dtype=object); iu={s:i for i,s in enumerate(o.Bu)}; id_={s:i for i,s in enumerate(o.Bd)}
        for (a,b),x in p.items():
            for (c,d),y in q.items():
                if x and y: r[iu[a|c<<4],id_[b|d<<4]]+=x*y*(-1)**(bin(b).count('1')*bin(c).count('1'))
        return toint(r)
    def solve(o,y):
        yf=(y/one_).astype(float); X=np.zeros(y.shape,dtype=object); r=yf.copy()
        for rep in range(2):
            r=r*o.par; x=np.zeros_like(r); p=r.copy(); rho=(r*r).sum(); tol=rho*1e-26
            for it in range(6000):
                q=o.K(p); al=rho/(p*q).sum(); x+=al*p; r=r-al*q; new=(r*r).sum()
                if new<tol: break
                p=r+new/rho*p; rho=new
            X=X+np.vectorize(lambda t:int(round(t*2**52))<<(SC-52),otypes=[object])(x)
            R=y*one_-(o.ku.astype(object).dot(X)+X.dot(o.kd.T.astype(object)))*one_-o.Dint*X; r=(R/(one_*one_)).astype(float)
        return X,float(np.sqrt((r*r).sum()))*(1+1e-9)
def contact(nm,con,second):
    P=full; R=mv if second else full; st={(a,b):None for a in (4,2) for b in ((4,6) if second else (4,2))}; res={}; sec={}; d2=6 if second else 2
    for (a,b) in st:
        n=(a+b)//2; sec.setdefault(n,Sec(n,n,second)); s=sec[n]; y=s.T(s.prod(P[a],R[b]),con); x,rn=s.solve(y); st[a,b]=(y,x,rn)
    def el(l,r): y=st[l][0]; _,x,rn=st[r]; return -float(Q(int((y*x).sum()),one_*one_)),float(Q(int((y*y).sum()),one_*one_))**.5*rn/(2*g)+1e-12/g
    E={0:el((4,4),(4,4)),1:el((2,4),(2,4)),2:el((4,d2),(4,d2)),3:el((2,d2),(2,d2))}; X=el((4,4),(2,6)) if second else el((2,4),(4,2)); err=sum(t[1] for t in E.values())
    V=E[3][0]+E[0][0]-E[1][0]-E[2][0]; print("B: %-7s X=%.9f+-%.0e V=%.9f+-%.0e u=%.9f u'=%.9f"%(nm,X[0],X[1],V,err,E[1][0]-E[0][0],E[2][0]-E[0][0]),flush=True); return [E[i][0] for i in range(4)],X[0],V,err+X[1]
Ei,Xi,Vi,_=contact('link',Cin,False)
if not Xi<0: out("link: X=%g"%Xi)
Ev,Xv,Vv,dq=contact('contact',Cve,mir)
if not Xv>10*dq: out("contact: pair hopping X=%.4f does not have the sign +"%Xv)
if not Vv<-10*dq: out("contact: V=%.4f is not negative"%Vv)
if not (Vi>1e-6 and Ei[0]-Ei[1]>1e-6 and abs(w1)>1e-6): out("signs of the link or d_0")
print("B: Gamma0>=%.6f |d0|=%.10f x0=%.9f y0=%.9f w0=%.9f J0=%.9f Delta0=%.10f"%(int(g*10**6)/1e6,abs(float(w1)),-Xi,Ei[0]-Ei[1],Vi,2*Xv,-Vv/(2*Xv)))
print("RESULT B OK")
