# Used by the proof of Theorem 2.6.  Constants of block (II) at t = U/8, unit U = 1, slot length 4, for Appendix A.
# usage: block2_constants.py blockII.json [hopping | contact | table]      (the last three are controls and must be refused)
# Everything is computed from exact rationals.  Levels, integrals of products of exponentials and operator norms are balls (python-flint);
# an upper bound c of a norm is certified by c^2 - X^T X > 0 (LDL^T in balls).  Double precision enters in three places, see Section 15.1:
# the upper sums for I(2), d_n and d_* (factor 1+1e-12 or 1+1e-10 on every sum), the decision which sectors of T_b need no certificate,
# and the recognition of equal energies.  Every entry of blockII.json is compared with the computed value; a wrong direction is refused.
import json,sys,time
from flint import arb,arb_mat,fmpq,ctx
import mpmath as mp, numpy as np
from itertools import product
ctx.prec=260; mp.mp.dps=75
TAB=json.load(open(sys.argv[1])); CONTROL=sys.argv[2] if len(sys.argv)>2 else ''
T0=fmpq(1,7) if CONTROL=='hopping' else fmpq(1,8); ELL=4; W0=1 if CONTROL=='contact' else 2
if CONTROL=='table': TAB['al']=.0177
LOWER=('eo','ge','J0lo','kaplo','z0')          # lower bounds; all other entries are upper bounds
def compare(names):
    for n in names:
        a,b=TAB[n],out[n]; a,b=(a,b) if isinstance(a,list) else ([a],[b])
        for k,(x,y) in enumerate(zip(a,b)):
            if not (x<=y if n in LOWER else x>=y): print('REFUSED: the table says %s[%d] = %.10g, computed %.10g'%(n,k,x,y)); print('RESULT refused'); sys.exit(1)
        if len(a)!=len(b): print('REFUSED: length of',n); print('RESULT refused'); sys.exit(1)
    print('table entries confirmed:',' '.join(names))
def A_(x): return arb(x) if not isinstance(x,mp.mpf) else arb(mp.nstr(x,70))
# --- Fock space: bits 0..5 = (site0 up, site0 dn, site1 up, ...); own construction by bit operations
def ann(m,j):                      # c_j |m>  -> (sign, m') or None
    if not (m>>j)&1: return None
    return (-1)**bin(m&((1<<j)-1)).count('1'), m^(1<<j)
def hop(m,i,j):                    # c*_i c_j
    r=ann(m,j)
    if r is None or (r[1]>>i)&1: return None
    s,m1=r; return s*(-1)**bin(m1&((1<<i)-1)).count('1'), m1|(1<<i)
Kq=[[fmpq(0)]*64 for _ in range(64)]
for m in range(64):
    d=fmpq(0)
    for s in range(3):
        u=(m>>(2*s))&1; v=(m>>(2*s+1))&1; d-= (fmpq(u)-fmpq(1,2))*(fmpq(v)-fmpq(1,2))
    Kq[m][m]+=d
    for s in (0,1):
        for a,b,t in ((0,1,-T0),(0,2,T0)):
            for i,j in ((2*a+s,2*b+s),(2*b+s,2*a+s)):
                r=hop(m,i,j)
                if r: Kq[r[1]][m]+=r[0]*t
aq=[]
for s in (0,1):
    M=[[fmpq(0)]*64 for _ in range(64)]
    for m in range(64):
        for site,v in ((0,W0),(1,1),(2,1)):
            r=ann(m,2*site+s)
            if r: M[r[1]][m]+=r[0]*v
    aq.append(M)
lab=[(bin(m&0b010101).count('1'),bin(m&0b101010).count('1')) for m in range(64)]
secs={}
for m in range(64): secs.setdefault(lab[m],[]).append(m)
V=[[mp.mpf(0)]*64 for _ in range(64)]; Ev=[]; L=[]; p=0
for l,ix in sorted(secs.items()):
    M=mp.matrix(len(ix)); 
    for i,a in enumerate(ix):
        for j,b in enumerate(ix): M[i,j]=mp.mpf(int(Kq[a][b].p))/int(Kq[a][b].q)
    e,q=mp.eigsy(M)
    for j in range(len(ix)):
        Ev.append(e[j]); L.append(l)
        for i,a in enumerate(ix): V[a][p+j]=q[i,j]
    p+=len(ix)
Vb=arb_mat([[A_(x) for x in r] for r in V]); Kb=arb_mat([[arb(x) for x in r] for r in Kq])
Eb0=min(Ev); E=[A_(e-Eb0) for e in Ev]
R=Vb.transpose()*Kb*Vb; S=Vb.transpose()*Vb; err=arb(0)
for i in range(64):
    for j in range(64):
        for d in (R[i,j]-(E[i]+A_(Eb0) if i==j else 0), S[i,j]-(1 if i==j else 0)):
            if not abs(d)<arb('1e-60'): print('STOP residual',i,j,d); sys.exit(1)
print('eigenbasis: all residuals below 1e-60 (so k is within 1e-57 of the model used)')
rad=arb(0,'1e-50'); E=[e+rad for e in E]
Aa=[Vb.transpose()*arb_mat([[arb(x) for x in r] for r in M])*Vb for M in aq]
Aa=[arb_mat([[ (M[i,j]+rad if abs(lab_i[0]-lab_j[0])+abs(lab_i[1]-lab_j[1])==1 else arb(0)) for j,lab_j in enumerate(L)] for i,lab_i in enumerate(L)]) for M in Aa]
fE=[float(e.mid()) for e in E]; order=sorted(range(64),key=lambda i:fE[i]); im=[i for i in order[:2] if L[i]==(1,1)][0]; ip=[i for i in order[:2] if L[i]==(2,2)][0]; assert abs(fE[im])<1e-40 and abs(fE[ip])<1e-40     # the kernel: one state with 2 and one with 4 electrons
odd=[(a+b)%2==1 for a,b in L]; ker=[i in (im,ip) for i in range(64)]; even=[(not odd[i]) and not ker[i] for i in range(64)]
out={}
lo=lambda x:float(x.lower()); hi=lambda x:float(x.upper())
out['eo']=min(lo(E[i]) for i in range(64) if odd[i]); out['ge']=min(lo(E[i]) for i in range(64) if even[i])
def posdef(M):
    n=M.nrows(); a=[[M[i,j] for j in range(i+1)] for i in range(n)]
    for k in range(n):
        d=a[k][k]
        if not d>0: return False
        for i in range(k+1,n):
            f=a[i][k]/d
            for j in range(k+1,i+1): a[i][j]-=f*a[j][k]
    return True
def fl(M): return np.array([[float(M[i,j].mid()) for j in range(M.ncols())] for i in range(M.nrows())])
def nrm(M):                        # certified upper bound of the operator norm
    if M.nrows()<M.ncols(): M=M.transpose()
    F=fl(M); c=np.linalg.norm(F,2)*(1+1e-7)
    if c==0: return 0.
    G=M.transpose()*M; n=G.nrows(); C=arb(c)*arb(c)
    ok=posdef(arb_mat([[ (C if i==j else arb(0))-G[i,j] for j in range(n)] for i in range(n)]))
    if not ok: print('STOP norm'); sys.exit(1)
    return float(c)
def sub(M,I,J): return arb_mat([[M[i,j] for j in J] for i in I])
r=[Aa[0][im,j]*Aa[1][j,ip] for j in range(64)]; js=[j for j in range(64) if abs(float(r[j].mid()))>1e-30 and odd[j]]
xp=[Aa[0][j,ip]*Aa[0][j,ip] for j in range(64)]; xm=[Aa[0][j,im]*Aa[0][j,im] for j in range(64)]; xi=[(a-b)/2 for a,b in zip(xp,xm)]
jx=[j for j in range(64) if odd[j]]; el=arb(ELL)
J0=4*sum((r[i]*r[j]/(E[i]+E[j]) for i in js for j in js),arb(0)); al=16/J0*sum((xi[i]*xi[j]/(E[i]+E[j]) for i in jx for j in jx),arb(0))
kap=4*sum((r[i]*r[j]*(el/(E[i]+E[j])-(1-(-el*(E[i]+E[j])).exp())/(E[i]+E[j])**2) for i in js for j in js),arb(0))
out.update(J0lo=lo(J0),J0hi=hi(J0),al=hi(al),kaplo=lo(kap),kaphi=hi(kap),z0=lo(kap/(el*J0)))
print({k:round(v,8) for k,v in out.items()}); compare(['eo','ge','J0lo','J0hi','al','kaplo','kaphi','z0'])
# --- grids
def ev_(M,s): 
    x=[(arb(s)*e).exp() for e in E]; return arb_mat([[M[i,j]*x[i]/x[j] for j in range(64)] for i in range(64)])
NA=16; alg=[]                      # ||a(s)||, s=k/8, k=0..16
for k in range(NA+1): alg.append(nrm(ev_(Aa[0],fmpq(k,8))))
par=[-1 if o else 1 for o in odd]
def Tnorm(s):
    As=[ev_(M,s) for M in Aa]; Ad=[ev_(M.transpose(),s) for M in Aa]; best=0.
    LL=[(arb_mat([[X[i,j]*par[j] for j in range(64)] for i in range(64)]),Y,sg) for X,Y,sg in ((Ad[0],As[0],1),(Ad[1],As[1],1),(As[0],Ad[0],-1),(As[1],Ad[1],-1))]
    sec={}
    for i in range(64):
        for j in range(64): sec.setdefault((L[i][0]+L[j][0],L[i][1]+L[j][1],int(odd[i])),[]).append((i,j))
    for key,J in sec.items():
        I=sec.get((key[0],key[1],1-key[2]))
        if not I or key[0]<key[1]: continue          # spin flip symmetry: (up,dn) and (dn,up) have equal norms
        M=[[arb(0)]*len(J) for _ in I]
        for a,(i,k) in enumerate(I):
            for b,(j,l) in enumerate(J):
                z=arb(0); nz=False
                for X,Y,sg in LL:
                    if odd[k]!=odd[l]:
                        u=X[i,j]; w=Y[k,l]
                        if not (u==0 or w==0): z+=sg*u*w; nz=True
                if nz: M[a][b]=z
        F=np.array([[float(z.mid()) for z in row] for row in M])
        if np.linalg.norm(F,2)>best*(1+1e-9): best=max(best,nrm(arb_mat(M)))
    return best
t0=time.time(); tau=[Tnorm(fmpq(k,4)) for k in range(9)]; print('tau',[round(x,3) for x in tau],'%.0fs'%(time.time()-t0)); print('alpha',[round(x,4) for x in alg])
out['alpha']=alg; out['tau']=tau
# --- slot operator: second divided difference of exp, by Hermite-Genocchi
from functools import lru_cache
def dd(x,y,z):
    M=arb_mat([[x,1,0],[0,y,1],[0,0,z]]).exp(); return M[0,2]
key=lambda e:round(e*1e12); cache={}
def TT(i,j,m,k):
    q=(key(fE[i]),key(fE[j]+fE[m]),key(fE[k]))
    if q not in cache: cache[q]=((el/2*(E[i]+E[k])).exp()*el*el*dd(-el*E[i],-el*(E[j]+E[m]),-el*E[k]))
    return cache[q]
D=[[arb(0)]*64 for _ in range(64)]
for (s1,s2,sg) in ((0,1,1),(1,0,-1)):
    nzr={i:[j for j in range(64) if abs(float(Aa[s1][i,j].mid()))>1e-40] for i in range(64)}; nzc={j:[k for k in range(64) if abs(float(Aa[s2][j,k].mid()))>1e-40] for j in range(64)}
    for i in range(64):
        for j in nzr[i]:
            for k in nzc[j]:
                D[i][k]+=sg*Aa[s1][i,j]*Aa[s2][j,k]*sum((r[m]*TT(i,j,m,k) for m in js),arb(0))
eps=arb(0,'1e-35')
Dm=arb_mat([[x/(kap/2)+eps for x in row] for row in D])
KK=[im,ip]; EV=[i for i in range(64) if even[i]]; OD=[i for i in range(64) if odd[i]]; allI=list(range(64))
print('kernel part of the normalised slot operator (should be S^-, entry (-,+)=1):',[[Dm[i,j].str(6) for j in KK] for i in KK])
out.update(n0=nrm(Dm),cLE=nrm(sub(Dm,EV,allI)),cO=nrm(sub(Dm,OD,OD)),cR=nrm(sub(Dm,KK,EV)))
# --- dressing constants
Lx=[(arb_mat([[X[i,j]*par[j]*sg for j in range(64)] for i in range(64)]),Y) for X,Y,sg in ((Aa[0].transpose(),Aa[0],1),(Aa[1].transpose(),Aa[1],1),(Aa[0],Aa[0].transpose(),-1),(Aa[1],Aa[1].transpose(),-1))]
G=[[arb(0)]*128 for _ in range(128)]
for X1,Y1 in Lx:
    for X2,Y2 in Lx:
        P=X1.transpose()*X2; Q=Y1.transpose()*Y2
        for i in range(64):
            for j in range(64):
                for a in (0,1):
                    for b in (0,1): G[2*i+a][2*j+b]+=P[i,j]*Q[KK[a],KK[b]]
def gnorm(G):                      # norm of a Gram matrix, certified; returns its square root
    n=len(G); F=np.array([[float(x.mid()) for x in r] for r in G]); c=np.linalg.eigvalsh((F+F.T)/2)[-1]*(1+1e-7)
    if not posdef(arb_mat([[ (arb(c) if i==j else arb(0))-G[i][j] for j in range(n)] for i in range(n)])): print('STOP gram'); sys.exit(1)
    return float(np.sqrt(c)*(1+1e-12))
out['tauP']=gnorm(G)
col=lambda M,j:arb_mat([[M[i,j]] for i in range(64)])
TP={}; yP={}
for a in (0,1):
    for b in (0,1):
        M=arb_mat(64,64)
        for X,Y in Lx: M+=col(X,KK[a])*col(Y,KK[b]).transpose()
        TP[a,b]=M; yP[a,b]=arb_mat([[(-M[i,j]/(E[i]+E[j]) if odd[i] and odd[j] else arb(0)) for j in range(64)] for i in range(64)])
ab=[(a,b) for a in (0,1) for b in (0,1)]
def ip2(M,N,f=lambda i,j:True): return sum((M[i,j]*N[i,j] for i in range(64) for j in range(64) if f(i,j)),arb(0))
out['y']=gnorm([[ip2(yP[p],yP[q]) for q in ab] for p in ab])
ZZ={p:sum((X*yP[p]*Y.transpose() for X,Y in Lx),arb_mat(64,64)) for p in ab}
for nm,f in (('ne',lambda i,j:even[i] and ker[j]),('nee',lambda i,j:even[i] and even[j]),('nE',lambda i,j:even[i])): out[nm]=gnorm([[ip2(ZZ[p],ZZ[q],f) for q in ab] for p in ab])
abc=[(a,b,c) for a in (0,1) for b in (0,1) for c in (0,1)]
def three(mask):                   # Gram matrix of (T23 y12 + T12 y23) f_a f_b f_c with z projected
    Pz=[1 if mask(q) else 0 for q in range(64)]; mk=lambda X:arb_mat([[X[q,s]*Pz[q] for s in range(64)] for q in range(64)])
    XM=[(mk(X),Y) for X,Y in Lx]; YM=[(X,mk(Y)) for X,Y in Lx]; G=[[arb(0)]*8 for _ in range(8)]
    g1={(p,q,u,v):(yP[p].transpose()*yP[q]) for p in ab for q in ab for u in (0,) for v in (0,)}; g2={(p,q):(yP[p]*yP[q].transpose()) for p in ab for q in ab}
    XX={(u,v):XM[u][0].transpose()*XM[v][0] for u in range(4) for v in range(4)}; YY={(u,v):YM[u][1].transpose()*YM[v][1] for u in range(4) for v in range(4)}; XY={(u,v):XM[u][0].transpose()*YM[v][1] for u in range(4) for v in range(4)}
    dot=lambda M,N:sum((M[i,j]*N[i,j] for i in range(64) for j in range(64)),arb(0))
    for I,(a,b,c) in enumerate(abc):
        for J,(d,e,f) in enumerate(abc):
            z=arb(0)
            for u in range(4):
                for v in range(4):
                    bb=(col(Lx[u][1],KK[c]).transpose()*col(Lx[v][1],KK[f]))[0,0]; z+=dot(g1[(a,b),(d,e),0,0],XX[u,v])*bb        # <T23y12,T23y12>: tr(Y^T Y' X^T X')
                    aa=(col(Lx[u][0],KK[a]).transpose()*col(Lx[v][0],KK[d]))[0,0]; z+=dot(g2[(b,c),(e,f)],YY[u,v])*aa
                    w1=yP[a,b].transpose()*col(Lx[v][0],KK[d]); w2=yP[e,f]*col(Lx[u][1],KK[c]); z+=(w1.transpose()*XY[u,v]*w2)[0,0]
                    w1=yP[d,e].transpose()*col(Lx[u][0],KK[a]); w2=yP[b,c]*col(Lx[v][1],KK[f]); z+=(w1.transpose()*XY[v,u]*w2)[0,0]
            G[I][J]=z
    return gnorm(G)
out['ns']=three(lambda q:True); out['nsE']=three(lambda q:even[q])
print({k:(round(v,6) if not isinstance(v,list) else '') for k,v in out.items()})
# --- upper sums for delta_n (n<=12), for I(l/2) and for the bond-twice constant; step 1/32
import math
H=1/32; n1=64
lg=lambda g,h,s:math.exp((1-(s/h-int(s/h)))*math.log(g[int(s/h)])+(s/h-int(s/h))*math.log(g[min(int(s/h)+1,len(g)-1)]))   # log-convex interpolation (upper bound)
up=1+1e-12
a32=[lg(alg,1/8,k*H)*up for k in range(n1+1)]; t32=[lg(tau,1/4,k*H)*up for k in range(n1+1)]
I=[0.]
for k in range(n1): I.append((I[-1]+H*(t32[k]+t32[k+1])/2)*up)
out['Im']=I[-1]
rho=[hi(abs(sum((r[m]*(-arb(k)/32*E[m]).exp() for m in js),arb(0)))) for k in range(2*n1+1)]
print('signs of rho coefficients:',set(np.sign([float(r[m].mid()) for m in js])), 'rho(0)=%.6f'%rho[0])
# |rho| is decreasing on [0,4]: rho>0 and -rho'>0 on 400 intervals
for k in range(400):
    u=arb(str((2*k+1)/200),'0.0051')
    f=sum((r[m]*(-u*E[m]).exp() for m in js),arb(0)); g=sum((r[m]*E[m]*(-u*E[m]).exp() for m in js),arb(0))
    if not ((f>0 and g>0) or (f<0 and g<0)): print('STOP rho monotone',k); sys.exit(1)
print('rho has one sign and |rho| decreases on [0,4]')
C=[1.]
for j in range(1,40): C.append(C[-1]*(5*j+1)/j)
def cell(F): c=[H*(F[k]+F[k+1])/2 for k in range(n1)]; return c[::-1]+c      # integrals of a convex even function over the 128 cells of [-2,2]
Mx=np.array([[rho[max(abs(i-j)-1,0)] for j in range(2*n1)] for i in range(2*n1)])
Fn=[np.array(cell([a32[k]*C[i]*(2*I[k])**i for k in range(n1+1)])) for i in range(13)]
out['d']=[float(sum(Fn[i]@Mx@Fn[n-i] for i in range(n+1)))*(1+1e-10) for n in range(13)]
P=[np.array(cell([a32[k]*I[k]**i for k in range(n1+1)])) for i in range(3)]
out['d2pp']=float(12*(P[2]@Mx@P[0]+2*P[1]@Mx@P[1]+P[0]@Mx@P[2]))*(1+1e-10)
print('Im %.3f d0 %.3f d1 %.4e d2 %.4e d2pp %.4e'%(out['Im'],*out['d'][:3],out['d2pp'])); compare([n for n in TAB if n not in ('eo','ge','J0lo','J0hi','al','kaplo','kaphi','z0')])
import resource; print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3))); print('RESULT block2_constants OK')
