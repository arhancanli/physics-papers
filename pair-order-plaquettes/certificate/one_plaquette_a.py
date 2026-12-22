"""CERTIFICATE FOR ONE PLAQUETTE (Table 2, facts (F1), (F2), (F3), (F4), (F5)), PROGRAM A.   usage: python3 one_plaquette_a.py U_num U_den [noflux|equal]
Lines marked CERT are rigorous: inertia by exact LDL^T over the rationals, ball arithmetic for the rest.
Second order: an approximate solution of (k+k')x = T|a>|b>, residual r evaluated in balls, error |y||r|/(2g).
'link' = the two bonds between facing sites of two plaquettes of one block, facts (F4).  'contact' = all four sites joined to the same sites of the neighbouring block, fact (F5).
For the contact the neighbour is written in the particle-hole variables c'_j = e_j d*_j, e=(+,-,+,-).  It becomes a second copy of the same plaquette k = h - mu0 N - e0,
and the contact -sum eta(c*_i d_j + h.c.) becomes -sum tau (c*_i c'*_j + c'_j c_i), tau = eta e_j.
Controls, wrong inputs that must be refused: noflux = flux 0 through the contact squares, equal = the same potential on both blocks."""
import sys, numpy as np
from flint import fmpq, fmpq_mat, arb, arb_mat, ctx
ctx.prec=200
U=fmpq(int(sys.argv[1]),int(sys.argv[2])); mode=sys.argv[3] if len(sys.argv)>3 else ''
assert mode in ('','noflux','equal'); esub=(1,-1,1,-1); fx=1 if mode=='noflux' else -1
IN=('AA',((1,0,1),(2,3,1))); VE=('AB',((0,0,1),(1,1,fx),(2,2,1),(3,3,fx)))
if mode=='equal': VE=('AA',VE[1])
def refuse(s): print("REFUSED:",s); print("RESULT A REFUSED"); sys.exit(1)
pc=lambda s:bin(s).count('1')
def c_mat(k):
    m=np.zeros((256,256),dtype=np.int64)
    for s in range(256):
        if s>>k&1: m[s^(1<<k),s]=(-1)**pc(s&((1<<k)-1))
    return m
C=[c_mat(k) for k in range(8)]
hop=-sum(C[i+o].T@C[j+o]+C[j+o].T@C[i+o] for i,j in ((0,1),(1,2),(2,3),(3,0)) for o in (0,4))
dbl=np.array([sum((s>>i&1)&(s>>(i+4)&1) for i in range(4)) for s in range(256)])
NT=np.array([pc(s) for s in range(256)]); par=np.diag((-1)**NT); sec={}
for s in range(256): sec.setdefault((pc(s&15),pc(s>>4)),[]).append(s)
Uf=float(U.p)/float(U.q); Hf=hop+Uf*np.diag(dbl)
def negs(ix,t):
    n=len(ix); A=[[fmpq(int(hop[a,b]))+(U*int(dbl[a])-t if a==b else 0) for b in ix] for a in ix]; neg=0
    for k in range(n):
        p=A[k][k]
        if p==0: raise ZeroDivisionError
        neg+= p<0
        for i in range(k+1,n):
            if A[i][k]!=0:
                f=A[i][k]/p
                for j in range(k,n):
                    if A[k][j]!=0: A[i][j]-=f*A[k][j]
    return neg
def rt(x):
    y=x.abs_upper(); return arb(10)**-40 if bool(y<arb(10)**-80) else y.sqrt().abs_upper()
sq=lambda t:t*t
rat=lambda x,b=40:fmpq(int(round(x*2**b)),2**b)
emin={k:np.linalg.eigvalsh(Hf[np.ix_(ix,ix)]) for k,ix in sec.items()}; d=fmpq(1,2**34); E={}
for N,k in ((2,(1,1)),(4,(2,2))):
    e=rat(emin[k][0]); assert negs(sec[k],e-d)==0 and negs(sec[k],e+d)==1; E[N]=(e-d,e+d)
mu=((E[4][0]-E[2][1])/2,(E[4][1]-E[2][0])/2); e0=(2*E[2][0]-E[4][1],2*E[2][1]-E[4][0]); fl=lambda q:float(q.p)/float(q.q)
muf=fl((mu[0]+mu[1])/2); e0f=fl((e0[0]+e0[1])/2)
ex=sorted((emin[k][j]-muf*sum(k)-e0f,k) for k in sec for j in range(len(sec[k])))
if ex[0][0]<-1e-7 or sum(v<1e-7 for v,k in ex)!=2: refuse("no pair binding: lowest levels on the degenerate line %s"%[(round(float(v),6),k) for v,k in ex[:3]])
gf=[v for v,k in ex if v>1e-9][0]; g=rat(gf*0.999)
for k,ix in sec.items():
    got=negs(ix,e0[1]+mu[1]*sum(k)+g)
    if got!=(1 if k in ((1,1),(2,2)) else 0): refuse("sector %s has %d levels below g"%(k,got))
print("CERT U=%s mu0=%.9f gap g>=%.7f; kernel of k = span{|2>,|4>} in all %d sectors"%(U,muf,fl(g),len(sec)))
def ground(k):
    ix=sec[k]; w,v=np.linalg.eigh(Hf[np.ix_(ix,ix)]); n=len(ix); H=arb_mat(fmpq_mat(n,n,[fmpq(int(hop[a,b]))+(U*int(dbl[a]) if a==b else 0) for a in ix for b in ix]))
    lam=arb(float(w[0]))-arb(2)**-30; x=arb_mat(n,1,[arb(float(t)) for t in v[:,0]]); M=arb_mat(n,n,[H[i,j]-(lam if i==j else 0) for i in range(n) for j in range(n)])
    for _ in range(7):
        x=M.solve(x); x=arb_mat(n,1,[x[i,0].mid() for i in range(n)]); s=sum((sq(x[i,0]) for i in range(n)),arb(0)).sqrt().mid(); x=arb_mat(n,1,[(x[i,0]/s).mid() for i in range(n)])
    hx=H*x; e=sum((x[i,0]*hx[i,0] for i in range(n)),arb(0)); r=rt(sum((sq(hx[i,0]-e*x[i,0]) for i in range(n)),arb(0))); gap2=rat(w[1])-rat(1e-6); assert negs(ix,gap2)==1
    full=[arb(0)]*256; j=max(range(n),key=lambda i:abs(float(x[i,0]))); sg=1 if float(x[j,0])>0 else -1
    for i in range(n): full[ix[i]]=sg*x[i,0]
    return full,e,(2*r/(arb(gap2)-e)).abs_upper()
v4,E4,d4=ground((2,2)); v2,E2,d2=ground((1,1)); mu0=(E4-E2)/2; e00=2*E2-E4; vec={4:v4,2:v2}; dv=max(d4,d2)
Dd=sum(s*(C[j+4]@C[i]+C[i+4]@C[j]) for i,j,s in ((0,1,1),(1,2,-1),(2,3,1),(3,0,-1)))
wd=sum((v2[a]*int(Dd[a,b])*v4[b] for a,b in zip(*np.nonzero(Dd))),arb(0))+arb(0,1)*(dv*32); print("CERT w=<2|D|4>=%s"%wd.str(12))
Kf=Hf-muf*np.diag(NT)-e0f*np.eye(256); w_,W=np.linalg.eigh(Kf)
sp=lambda M:[(int(a),int(b),int(M[a,b])) for a,b in zip(*np.nonzero(M))]
def app(Ms,v):
    out=[arb(0)]*256
    for a,b,x in Ms: out[a]+=x*v[b]
    return out
Cu=[sp(C[i].T@par) for i in range(8)]; Cd=[sp(par@C[i]) for i in range(8)]; Du=[sp(C[i].T) for i in range(8)]; Dn=[sp(C[i]) for i in range(8)]
def T_on(con,a,b):
    kind,bonds=con; M={}
    for i,j,eta in bonds:
        for o in (0,4):
            # c+_i d_j = (c+_i P)(x)d_j,  d+_j c_i = (P c_i)(x)d+_j ; particle-hole copy: d_j -> e_j d+_j
            tau=eta if kind=='AA' else eta*esub[j]; pairs=((Cu[i+o],Dn[j+o]),(Cd[i+o],Du[j+o])) if kind=='AA' else ((Cu[i+o],Du[j+o]),(Cd[i+o],Dn[j+o]))
            for L,R in pairs:
                la=app(L,vec[a]); rb=[(n,x) for n,x in enumerate(app(R,vec[b])) if x!=0]
                for m in range(256):
                    if la[m]!=0:
                        for n,x in rb: M[m,n]=M.get((m,n),arb(0))-tau*la[m]*x
    return M
nb=[[] for _ in range(256)]
for a,b,x in sp(hop): nb[b].append((a,x))
diag=[arb(U)*int(dbl[s])-mu0*int(NT[s])-e00 for s in range(256)]
def Kap(X):
    Y={}
    for (m,n),x in X.items():
        Y[m,n]=Y.get((m,n),arb(0))+(diag[m]+diag[n])*x
        for a,c in nb[m]: Y[a,n]=Y.get((a,n),arb(0))+c*x
        for a,c in nb[n]: Y[m,a]=Y.get((m,a),arb(0))+c*x
    return Y
def solve(M):
    X={}; R=dict(M)
    for it in range(3):
        F=np.zeros((256,256))
        for (m,n),x in R.items(): F[m,n]=float(x.mid())
        G=W.T@F@W; dd=w_[:,None]+w_[None,:]; G=np.where(np.abs(G)>1e-13*max(1e-300,np.abs(F).max()),G/np.where(np.abs(dd)<1e-7,1,dd),0); Z=W@G@W.T
        for m,n in zip(*np.nonzero(np.abs(Z)>1e-22*max(np.abs(Z).max(),1e-300))):
            if NT[m]%2 and NT[n]%2: X[m,n]=(X.get((m,n),arb(0))+arb(float(Z[m,n]))).mid()
        KX=Kap(X); R={k:M.get(k,arb(0))-KX.get(k,arb(0)) for k in set(M)|set(KX)}
    return X,rt(sum((sq(x) for x in R.values()),arb(0)))
ip=lambda A,B:sum((x*B[k] for k,x in A.items() if k in B),arb(0))
def contact(nm,con):
    nT=arb(2*len(con[1])); TT={(a,b):T_on(con,a,b) for a in (4,2) for b in (4,2)}; res={}
    sol={k:solve(TT[k]) for k in TT}; hopl,hopr=((2,4),(4,2)) if con[0]=='AA' else ((4,4),(2,2))
    for q,l,r in (("e44",(4,4),(4,4)),("e22",(2,2),(2,2)),("e42",(4,2),(4,2)),("e24",(2,4),(2,4)),("X",hopl,hopr)):
        x,rr=sol[r]; err=rt(ip(TT[l],TT[l]))*rr/(2*arb(g))+4*nT*nT*dv/(2*arb(g)); res[q]=-ip(TT[l],x)+arb(0,1)*err.abs_upper()
    V=res["e44"]+res["e22"]-res["e42"]-res["e24"]; u=res["e24"]-res["e44"]; X=res["X"]
    print("CERT %-7s: X=%s V=%s u=%s e42-e24=%.1e"%(nm,X.str(12),V.str(12),u.str(12),float(abs(res["e42"]-res["e24"]).abs_upper())),flush=True); return X,V,u
def rotation(v):                             # <v|R|v> for the quarter turn i -> i+1
    r=arb(0)
    for s in range(256):
        im=[(k%4+1)%4+4*(k//4) for k in range(8) if s>>k&1]; sg=1
        for a in range(len(im)):
            for b in range(a+1,len(im)): sg*=-1 if im[a]>im[b] else 1
        r+=sg*v[s]*v[sum(1<<k for k in im)]
    return r
r2,r4=rotation(v2),rotation(v4); print("CERT quarter turn: <2|R|2>=%s, <4|R|4>=%s (both vectors are simple, so the values are +1 or -1)"%(r2.str(6),r4.str(6))); assert r2>0.9 and r4<-0.9 and dv<arb("0.01")
Xi,Vi,ui=contact('link',IN)
if not (Xi<0 and Vi>0 and ui<0): refuse("signs of the link")
Xv,Vv,uv=contact('contact',VE)
if not Xv>0: refuse("contact: pair hopping X=%s does not have the sign +"%Xv.str(6))
if not Vv<0: refuse("contact: V=%s is not negative"%Vv.str(6))
if not abs(wd)>0: refuse("d_0 is not separated from 0")
f6=lambda x:int(x*10**6)/1e6
print("CERT Gamma0>=%.6f |d0|=%s x0=%s y0=%s w0=%s J0=%s Delta0=%s"%(f6(fl(g)),abs(wd).str(12),(-Xi).str(12),(-ui).str(12),Vi.str(12),(2*Xv).str(12),(-Vv/(2*Xv)).str(12)))
print("RESULT A OK")
