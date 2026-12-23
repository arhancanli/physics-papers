#!/usr/bin/env python3
"""PROGRAM B. Independent verification of the finite Moore-Read certificate (bosons, planar limit).  Shares no code with program A.
Method: explicit N-body Fock states, N = 3,4,5,6, in the orthonormal modes e_m = z^m/sqrt(m!), 200-bit ball arithmetic.  Every operator is a matrix
between N-body spaces.  T_p comes from the commutator recursion T_p = [T_{p-1},A]/sqrt(3p), T_0 = c_0^3/sqrt6, A = sum sqrt(m+1) c^dag_m c_{m+1}.
sum F^dag F is computed on N-body states; its n-body parts come from inclusion-exclusion over N (no normal ordering); H^2 likewise.
Average over motions: 3/n times the trace over centre-of-mass descendants.  Positivity: congruence to nearly the identity, then Gershgorin.
Dimension of range(H_n) from the counting of zero modes by partitions with l_i - l_{i+2} >= 2.
Checks (F1), (F2), (F3) of Section 8 of the paper with del = eps/lam, lam_5 = 0.66, lam_6 = 0.61 (only a change of names: (F1) is tested with del H_n).
Also tests that C_n obtained from H^2 on n particles is 3(-1/3)^D w4 w4^T, 3(-2/3)^D w5 w5^T, w6 w6^T with the vectors w of (8.1), (8.2).
usage: progB.py cert.json.gz [--break]"""
import sys,json,gzip,math,time
import numpy as np
from fractions import Fraction
from flint import arb,arb_mat,fmpz_mat,fmpq,ctx
ctx.prec=200; T0=time.time(); say=lambda *a: print('B:',*a,f'[{time.time()-T0:.0f}s]',flush=True)
C=json.load(gzip.open(sys.argv[1],'rt')); LMB={5:Fraction(66,100),6:Fraction(61,100)}; BRK='--break' in sys.argv
rat=lambda s: arb(fmpq(Fraction(s).numerator,Fraction(s).denominator)); theta=Fraction(C['theta']); D5,D6=C['cap5'],C['cap6']; TOP={3:D5,4:D5,5:D5,6:D6}; bad=[]
if not 0<theta<1: bad.append('theta')
sp={}
def space(n,M):
    if (n,M) not in sp:
        def gen(k,top,rem):          # occupations written with the largest orbital first
            if k==0:
                if rem==0: yield ()
                return
            for x in range(min(top,rem),-1,-1):
                if x*k<rem: break
                for y in gen(k-1,x,rem-x): yield (x,)+y
        L=list(gen(n,M,M)) if M>=0 else []; sp[n,M]=(L,{s:i for i,s in enumerate(L)})
    return sp[n,M]
rt=[arb(k).sqrt() for k in range(400)]
bose=(lambda k: rt[1]) if BRK else (lambda k: rt[k])
def minus(s,m): i=s.index(m); return s[:i]+s[i+1:]
def plus(s,m):
    i=0
    while i<len(s) and s[i]>=m: i+=1
    return s[:i]+(m,)+s[i:]
def sparse2mat(d,r,c):
    Z=arb_mat(r,c)
    for (i,j),v in d.items(): Z[i,j]=v
    return Z
Cm={}
def cmat(m,n,M):          # c_m : (n,M) -> (n-1,M-m)
    if (m,n,M) not in Cm:
        L,_=space(n,M); _,ix=space(n-1,M-m); Cm[m,n,M]=sparse2mat({(ix[minus(s,m)],j):bose(s.count(m)) for j,s in enumerate(L) if m in s},len(ix),len(L))
    return Cm[m,n,M]
Am={}
def Adown(n,M):           # A : (n,M) -> (n,M-1)
    if (n,M) not in Am:
        L,_=space(n,M); _,ix=space(n,M-1); d={}
        for j,s in enumerate(L):
            for m in set(s):
                if m: u=minus(s,m); w=plus(u,m-1); k=(ix[w],j); d[k]=d.get(k,arb(0))+rt[m]*bose(s.count(m))*bose(w.count(m-1))
        Am[n,M]=sparse2mat(d,len(ix),len(L))
    return Am[n,M]
Tm={}
def Tmat(p,n,M):          # T_p : (n,M) -> (n-3,M-p)
    if M<p or n<3: return None
    if (p,n,M) not in Tm:
        r,c=len(space(n-3,M-p)[0]),len(space(n,M)[0])
        if p==0:
            Z=arb_mat(r,c)
            if r: Z=cmat(0,n-2,M)*cmat(0,n-1,M)*cmat(0,n,M)*(1/rt[6])
        else:
            Z=arb_mat(r,c)
            if r and M>=1:
                x=Tmat(p-1,n,M-1)
                if x is not None and x.nrows(): Z=Z+x*Adown(n,M)
                if space(n-3,M-p+1)[0]: Z=Z-Adown(n-3,M-p+1)*Tmat(p-1,n,M)
                Z=Z*(1/rt[3*p])
        Tm[p,n,M]=Z
    return Tm[p,n,M]
# ---- the operators, acting on explicit states
q=C['q']; fams=[]
for F in C['families']:
    L=fmpz_mat(F['rows']); G=(L.transpose()*L).tolist(); ops=[]
    for I,J,p,e in F['ops']:
        w=(arb(math.prod(math.factorial(x) for x in I+J)*6*math.factorial(p))*arb(3)**p).sqrt()*arb(2)**(-e-q)
        lim=D6 if len(I)+len(J)==3 else D5
        if [len(I),len(J)] not in [[0,0],[1,1],[0,1],[1,2],[1,0],[2,1]] or p+sum(I)+sum(J)>lim or len(I)-len(J)!=F['charge'] or p+sum(J)-sum(I)!=F['t']: bad.append('operator')
        ops.append((tuple(I),tuple(J),p,w))
    fams.append((F['charge'],F['t'],ops,G))
Tsp={}
def cJT(J,p,n,M):         # nonzero entries of c_J T_p on (n,M): list (state, column, value)
    if (J,p,n,M) not in Tsp:
        if not J:
            Z=Tmat(p,n,M); O=space(n-3,M-p)[0]; l=[] if Z is None else [(O[i],j,Z[i,j]) for i in range(len(O)) for j in range(Z.ncols()) if not Z[i,j].contains(0)]
        else: l=[(minus(s,J[0]),j,v*bose(s.count(J[0]))) for s,j,v in cJT(J[1:],p,n,M) if J[0] in s]
        Tsp[J,p,n,M]=l
    return Tsp[J,p,n,M]
def FdagF(n,M):
    d=len(space(n,M)[0]); K=[[arb(0)]*d for _ in range(d)]
    for ch,t,ops,G in fams:
        if n-3+ch<0 or M-t<0: continue
        rows={}
        for k,(I,J,p,w) in enumerate(ops):
            if n<3+len(J) or M<p+sum(J): continue
            for s,j,v in cJT(J,p,n,M):
                for i in I: s2=plus(s,i); v=v*bose(s2.count(i)); s=s2
                r=rows.setdefault(s,{}).setdefault(k,{}); r[j]=r.get(j,arb(0))+v*w
        for s,R in rows.items():
            ks=list(R); cs=sorted({j for r in R.values() for j in r}); pos={j:a for a,j in enumerate(cs)}; O=arb_mat(len(ks),len(cs))
            for a,k in enumerate(ks):
                for j,v in R[k].items(): O[a,pos[j]]=v
            X=(O.transpose()*(arb_mat([[arb(G[k][l]) for l in ks] for k in ks])*O)).tolist()
            for a,ja in enumerate(cs):
                Ka=K[ja]; Xa=X[a]
                for b,jb in enumerate(cs): Ka[jb]+=Xa[b]
    return arb_mat(K)
def lift(Y,n,M):          # sum_m c^dag_m Y(M-m) c_m on (n,M)
    Z=None
    for m in range(M+1):
        if space(n-1,M-m)[0] and Y[M-m] is not None: c=cmat(m,n,M); z=c.transpose()*(Y[M-m]*c); Z=z if Z is None else Z+z
    return Z
kap={3:{},4:{},5:{},6:{}}; Cn={4:{},5:{},6:{}}; low={}; lowC={}   # low[n][M] = sum_{k<n} L_k(kappa_k)/(suitable factorial) prepared for the next lift
def Hn(n,M):
    Z=None
    for p in range(M+1):
        x=Tmat(p,n,M)
        if x is not None and x.nrows(): z=x.transpose()*x; Z=z if Z is None else Z+z
    return Z
Hs={}
for M in range(D5+1): kap[3][M]=FdagF(3,M)
say('three-body part done')
LK={3:{3:kap[3]}}; LC={}          # LK[n][k][M] = L_k(kappa_k) on n particles
for n in (4,5,6):
    LK[n]={}; LC[n]={}
    for k in range(3,n): LK[n][k]={M:lift(LK[n-1][k],n,M)*(arb(1)/(n-k)) for M in range(TOP[n]+1)}
    for k in range(4,n): LC[n][k]={M:lift(LC[n-1][k],n,M)*(arb(1)/(n-k)) for M in range(TOP[n]+1)}
    LK[n][n]={};LC[n][n]={}
    for M in range(TOP[n]+1):
        X=FdagF(n,M)
        for k in range(3,n): X=X-LK[n][k][M]
        LK[n][n][M]=X; H=Hn(n,M); Hs[n,M]=H; Y=H*H-H
        for k in range(4,n): Y=Y-LC[n][k][M]
        LC[n][n][M]=Y
    Tsp.clear(); say(f'{n}-body parts done, largest space {len(space(n,TOP[n])[0])}')
eta=arb(0)
for p in range(D5+1): t=Tmat(p,3,p); eta+=(t*LK[3][3][p]*t.transpose())[0,0]
def count(n,M):           # dim range(H_n) at total degree M = all partitions minus zero modes (admissible partitions)
    return sum(1 for s in space(n,M)[0] if any(s[i]-s[i+2]<2 for i in range(n-2))) if M>=0 else 0
flo=lambda Z: np.array([[float(x.mid()) for x in r] for r in Z.tolist()])
def wvec(n,D):           # (8.1), (8.2): w_n = W_n xi_D, built from T_p^dag matrices and explicit pair states
    d=len(space(n,D)[0]); w=arb_mat(d,1); k=n-3
    for p in range(D+1):
        r=D-p; sg=(-1)**r*rt[1]*arb(math.comb(D,p)).sqrt()
        if n==6: v=Tmat(r,3,r).transpose(); sg=sg/arb(2**D).sqrt()
        else:
            v=arb_mat(len(space(k,r)[0]),1); sg=sg*(arb(k)**p*arb(3)**r/arb(n)**D).sqrt()
            if k==1: v[0,0]=arb(1)
            else:
                for i in range(r+1):
                    s=tuple(sorted((i,r-i),reverse=True)); v[space(2,r)[1][s],0]+=(arb(math.comb(r,i))/2**r/2).sqrt()*(rt[2] if s[0]==s[1] else 1)
        w=w+Tmat(p,n,D).transpose()*v*sg
    return w
def positive(S):
    d=S.nrows(); V=arb_mat(d,d)
    for i in range(d): V[i,i]=arb(1)
    for it in range(14):
        E=V.transpose()*S*V; L=E.tolist()
        if any(L[i][i]<0 for i in range(d)): return False,None
        g=[L[i][i]-sum((abs(L[i][j]) for j in range(d) if j!=i),arb(0)) for i in range(d)]
        if all(x>0 for x in g): return True,min(float((x/L[i][i]).mid()) for i,x in enumerate(g))
        dg=[math.sqrt(max(float(L[i][i].mid()),1e-300)) for i in range(d)]; A=np.array([[float((L[i][j]/dg[i]/dg[j]).mid()) for j in range(d)] for i in range(d)])
        if not np.isfinite(A).all(): return False,None
        try: e,U=np.linalg.eigh((A+A.T)/2)
        except np.linalg.LinAlgError: return False,None        # no congruence found: refuse
        W=(U/np.sqrt(np.maximum(e,1e-12)))/np.array(dg)[:,None]; V=V*arb_mat([[arb(float(x)) for x in r] for r in W])
    return False,None
nb=0; mg=[]
aa={4:C['a4'],5:C['a5'],6:{}}; ee={4:{},5:C['e5'],6:C['e6']}
if any(Fraction(v)<0 for x in list(aa.values())+list(ee.values()) for v in x.values()): bad.append('sign')
for n in (4,5,6):
    if any(int(k)>TOP[n] for x in (aa[n],ee[n]) for k in x): bad.append('allowance above cut-off')
    for D in range(TOP[n]+1):
        r=count(n,D)-count(n,D-1)
        if r==0: continue
        d=len(space(n,D)[0]); H=Hs[n,D]; Af=flo(Adown(n,D)) if D else np.zeros((0,d))
        ker=np.eye(d)
        if D: u,s,vt=np.linalg.svd(Af); ker=vt[int((s>1e-8).sum()):].T
        ev,U=np.linalg.eigh(ker.T@flo(H)@ker); W=ker@U[:,ev>1e-8]
        if W.shape[1]!=r: bad.append(f'dimension {n,D}'); continue
        y=H*arb_mat([[arb(float(x)) for x in row] for row in W]); R=y; z=y; one=1/rt[n]
        for k in range(1,D+1):
            z=Adown(n,D-k+1)*z*one
            if not z.nrows(): break
            x=z
            for l in range(k): x=Adown(n,D-k+l+1).transpose()*x*one
            R=R+x*(arb((-1)**k)/math.factorial(k))
        c=R.transpose()*(LC[n][n][D]*R); S=c*(1-rat(theta)) if n==6 else c
        yw=R.transpose()*wvec(n,D); ww=yw*yw.transpose(); df=(c-ww*(1 if n==6 else 3*(-arb(n-3)/3)**D)).tolist()
        if not all(x.contains(0) and x.rad()<1e-30 for x in sum(df,[])): bad.append(f'C{n} formula {D}')
        a=aa[n].get(str(D))
        if a: S=S+ww*rat(a)
        e=ee[n].get(str(D))
        if e: S=S+R.transpose()*(H*R)*rat(Fraction(e)/LMB[n])
        psi=R
        for M in range(D,TOP[n]+1):
            k=M-D; f3=arb(1) if BRK else arb(3)/n
            S=S-psi.transpose()*(LK[n][n][M]*psi)*(f3/math.factorial(k))
            if M<TOP[n]: psi=Adown(n,M+1).transpose()*psi*one
        S=(S+S.transpose())*arb(0.5); good,m=positive(S); nb+=1
        if not good: bad.append(f'block {n,D}')
        else: mg.append(m)
say(nb,'blocks, not positive or wrong:',bad[:6],'least Gershgorin margin %.2f'%(min(mg) if mg else -1),'eta',eta.str(12))
# ---- (F2), (F3).  1/th_D = e^D D!/D^D with the rational bound e < 2.7182818284590452354; Poisson maxima and mubar in closed form
E1=Fraction(27182818284590452354,10**19); fa=math.factorial
def ith(D): return E1**D*Fraction(fa(D),D**D) if D else Fraction(1)
def PF(j,l): return sum(((-arb(l)).exp()*arb(l)**i/fa(i) for i in range(j+1)),arb(0))       # P(Poisson(l) <= j)
def pmax(l): return max(((-rat(l)).exp()*rat(l)**i/fa(i) for i in range(int(l)+2)),key=lambda x: float(x.mid()))
def cell(j): return PF(j,j)-PF(j,j+1)                                                          # int_j^{j+1} m(l) dl,  m(l) = e^-l l^j/j!
def cell1(j): return (PF(j+1,j)-PF(j+1,j+1))*(j+1)                                            # int_j^{j+1} l m(l) dl
def mub(n,D):          # int_0^1 (k-1)(1-u)^(k-2) m(4Du) du
    N=4*D; a=sum((cell(j) for j in range(N)),arb(0))/N
    return a if n==5 else 2*a-2*sum((cell1(j) for j in range(N)),arb(0))/N**2
co={5:(6,6),6:(42,54)}; Pr=lambda n,D: Fraction(n,3)*Fraction(math.comb(D+n-4,n-4),fa(n-3))*ith(D)
first=D5+1 if D5%2==0 else D5+2; last=121; Od=list(range(first,last+1,2)); T2={};T3={}
T2['a4']=sum(Fraction(v)*Fraction(8,3)*ith(int(k)) for k,v in aa[4].items()); T3['a4']=sum((rat(Fraction(v)*Fraction(4,3)*ith(int(k)))*pmax(Fraction(4*int(k))) for k,v in aa[4].items()),arb(0))
T2['a5']=sum(Fraction(v)*Fraction(5,3)*ith(int(k)) for k,v in aa[5].items()); T3['a5']=sum((rat(Fraction(v)*Fraction(10,3)*ith(int(k)))*pmax(Fraction(5*int(k),2)) for k,v in aa[5].items()),arb(0))
h=[(5*Fraction(2,3)**D+8*Fraction(1,3)**D)*ith(D) for D in Od]; T2['tail']=sum(h)+h[-1]     # odd terms fall by more than one half per step
T3['tail']=sum((rat(10*Fraction(2,3)**D*ith(D))*pmax(Fraction(5*D,2))+rat(4*Fraction(1,3)**D*ith(D))*pmax(Fraction(4*D)) for D in Od),arb(0))+rat(2*h[-1])
for n in (5,6):
    T2[f'del{n}']=sum((Fraction(v)/LMB[n]*co[n][0]*Pr(n,int(k)) for k,v in ee[n].items()),Fraction(0)); T3[f'del{n}']=sum((rat(Fraction(v)/LMB[n]*co[n][1]*Pr(n,int(k)))*mub(n,int(k)) for k,v in ee[n].items()),arb(0))
f2=eta+rat(sum(T2.values())); f3=sum(T3.values(),arb(0))
if not f2<1: bad.append('F2')
if not f3<rat(theta): bad.append('F3')
print('B: (F2) terms: eta',eta.str(8,radius=False),' '.join(f'{k} {float(v):.6g}' for k,v in T2.items())); print('B: (F3) terms:',' '.join(f'{k} {float(v.mid()):.6g}' for k,v in T3.items()))
print('RESULT B','REFUSED' if bad else 'VERIFIED','(F1) blocks',nb,'(F2)',f2.str(12),'(F3)',f3.str(8),'theta',theta,'g_* >=',(1-f2).str(8),bad[:3],f'time {time.time()-T0:.0f}s',flush=True)
