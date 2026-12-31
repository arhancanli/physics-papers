# Theorem A, exact certificate for N = (2 or 10) + k electrons: Slater determinants, exact rational integrals (integrals.py), integer arithmetic at scale 2^-52.
# usage: theorem_a.py n k1 k2 [overflow]     n = 2: k = 1..8 (N = 3..10), n = 3: k = 1..18 (N = 11..28)
# Proves, with the term (S, L, parity) of Hund's rules: (C0) the lowest level is above Elo; (C1) in the block M_S = 0 or 1/2, M_L = 0, parity p at most one level is <= E*;
# (C2) none in the block of the other parity; (C3) a state with M_S = S, M_L = L, parity p lies below E_up < E*; (C4) none <= E* with M_S = S+1; (C5) none <= E* with M_L = L+1.
# Controls for EVERY N: low (Elo raised by 4*10^-4), wrongS (2S+1 raised by 2), wrongL (L raised by 1) must be refused. overflow: scale 2^-58, the guard of the 64-bit integers must stop the run.
import sys,os,resource,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from itertools import combinations
from math import isqrt,floor,ceil
from scipy.linalg import eigh
from integrals import *
PEAK=0
def big(*x):   # all listed bounds together must stay below 2^62: then no sum and no shift can leave the 64-bit integers
    global PEAK; s=sum(int(y) for y in x); PEAK=max(PEAK,s)
    if s>=1<<62: print('int64 bound exceeded: no certificate'); raise SystemExit(3)
damage=sys.argv[4] if len(sys.argv)>4 else ''; Q=58 if damage=='overflow' else 52; ONE=1<<Q; n=int(sys.argv[1]); NC={2:2,3:10}[n]; ORB=[(l,m) for l in range(n) for m in range(-l,l+1)]; no=len(ORB)
def rnd(x): return (2*x.numerator*ONE+x.denominator)//(2*x.denominator)          # nearest integer to x*2^52, error <= 1/2
def rndsqrt(x,y2):  # x/sqrt(y2)*2^52 to error <= 1
    r=x*x/y2; v=isqrt((r.numerator<<(2*Q))//r.denominator); return v if x>0 else -v
EPS={l:corepot(n,l) for l in range(n)}; EC=coreE(n)
eI={l:rnd(EPS[l]) for l in EPS}; ecI=rnd(EC); big(abs(ecI))
W={}
for a in range(no):
    for b in range(no):
        for c in range(no):
            for d in range(no):
                if ORB[a][1]+ORB[b][1]==ORB[c][1]+ORB[d][1] and (ORB[a][0]+ORB[b][0]+ORB[c][0]+ORB[d][0])%2==0:
                    x=V(n,ORB[a],n,ORB[b],n,ORB[c],n,ORB[d])
                    if x: W.setdefault((c,d),[]).append((a,b,rndsqrt(x,nrm(n,ORB[a])*nrm(n,ORB[b])*nrm(n,ORB[c])*nrm(n,ORB[d]))))
WM=max(abs(x[2]) for v in W.values() for x in v)
def mem():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if r>280: raise SystemExit(f'STOP: {r:.0f} MB')
def dets(k,ms2,ML,par):
    nu=(k+ms2)//2; nd=k-nu; R=[]
    if nu>no or nd<0: return R
    dn={}
    for d in combinations(range(no),nd): dn.setdefault((sum(ORB[a][1] for a in d),sum(ORB[a][0] for a in d)%2),[]).append(sum(1<<(a+no) for a in d))
    for u in combinations(range(no),nu):
        R+=[sum(1<<a for a in u)|x for x in dn.get((ML-sum(ORB[a][1] for a in u),(par+sum(ORB[a][0] for a in u))%2),())]
    return R
def build(D):   # integer matrix; every entry differs from 2^52 * (true entry) by at most 400 (at most 153 pairs, each direct and exchange with error <= 1, 18 one-body terms, 1 constant)
    kk=bin(D[0]).count('1') if D else 0; big(abs(ecI),kk*max(map(abs,eI.values())),kk*(kk-1)*WM); ix={d:i for i,d in enumerate(D)}; A=np.zeros((len(D),len(D)),dtype=np.int64)
    for j,d in enumerate(D):
        occ=[p for p in range(2*no) if d>>p&1]; A[j,j]+=ecI+sum(eI[ORB[p%no][0]] for p in occ)
        for x in range(len(occ)):
            for y in range(x+1,len(occ)):
                p,q=occ[x],occ[y]; d2=d&~(1<<p)&~(1<<q); s0=x+y-1
                for a,b,w in W.get((p%no,q%no),()):
                    r=a+(p//no)*no; s=b+(q//no)*no
                    if r==s or d2>>r&1 or d2>>s&1: continue
                    lo,hi=min(r,s),max(r,s); g=s0+bin(d2&((1<<lo)-1)).count('1')+bin(d2&((1<<hi)-1)).count('1')+(r>s)
                    A[ix[d2|1<<r|1<<s],j]+=-w if g&1 else w
    for i in range(1,len(D)):
        if abs(A[i,:i]-A[:i,i]).max()>4: raise SystemExit('not symmetric')
        A[:i,i]=A[i,:i]
    return A   # lower triangle decides (the true matrix is symmetric)
def posdef(A,E,u=None):  # proves (matrix - E) > 0, or (matrix + 64 u u^T - E) > 0 with u = integers/2^20; E = Fraction. Returns the certified margin or None
    m=len(A)
    if m==0: return float('inf')
    mem(); mx=lambda Y: max(abs(Y.max()),abs(Y.min())); big(mx(A),abs(rnd(E))+1,0 if u is None else int(mx(u))**2<<(Q-34)); B=A.copy(); B[np.diag_indices(m)]-=rnd(E)+1; err=401
    if u is not None: B+=np.outer(u,u)*(1<<(Q-40+6))
    X=B.astype(float)/ONE; tau=1e-4
    X[np.diag_indices(m)]-=tau
    try: C=np.linalg.cholesky(X)
    except np.linalg.LinAlgError: return None
    del X; C=np.tril(C); C*=2**26; I=np.rint(C,out=C).astype(np.int64); del C; I1=(I+(1<<13))>>14; I0=I-(I1<<14); del I
    if max(abs(I1).max(),abs(I0).max())>1<<19 or m>1<<13: raise SystemExit('split too large')   # products below 2^38, sums below 2^51: exact in double
    f1=I1.astype(float); del I1; f0=I0.astype(float); del I0; T=f1@f1.T; big(mx(B),int(mx(T))<<28); T=T.astype(np.int64); T<<=28; B-=T; del T; T=f1@f0.T; del f1; big(mx(B),int(mx(T))<<15); T=T.astype(np.int64); T<<=14; B-=T; B-=T.T; del T; T=f0@f0.T; del f0; big(mx(B),mx(T)); B-=T.astype(np.int64); del T; big(m*int(mx(B)),m*err)
    R=B; mem(); dg=np.diag(R).copy(); off=abs(R).sum(1)-abs(dg); mg=int((dg-off).min())-m*err   # Gershgorin for the exact residual, rounding of all entries included
    return mg/ONE if mg>0 else None
def low(A,cnt=2):
    return eigh(A.astype(float)/ONE,subset_by_index=[0,min(cnt,len(A))-1])
def rule(N):   # Hund's first two rules for the configuration 1s; 2s, 2p; 3s, 3p, 3d filled in this order
    nn=1+(N>2)+(N>10); r=N-[0,0,2,10][nn]; S=L=p=0
    for l in range(nn):
        q=min(r,4*l+2); r-=q; h=q if q<=2*l+1 else 4*l+2-q; S+=h; L+=sum(range(l,l-h,-1)); p+=l*q
    return S+1,L,p%2
def trial(k,S2_,L0,p0):   # upper end of the mean energy of a state with M_S = S, M_L = L; None if there is no such state
    D=dets(k,S2_-1,L0,p0)
    if not D: return None
    G=build(D); g=low(G,1)[1][:,0]; z=[int(x) for x in np.rint(g*2**22)]; nz=[i for i,x in enumerate(z) if x]
    num=sum(z[i]*int(G[i,j])*z[j] for i in nz for j in np.nonzero(G[i])[0].tolist()); zz=sum(x*x for x in z)
    e=F(num,zz*ONE)+F(401*len(D),ONE); return F(-((-e.numerator*10**6)//e.denominator),10**6)
def Z0(N,Eup,Es):   # E_up (K/(E*-E_up) + 1/c), K = (N-1) sqrt(N (1+|E0|/c)/c), rounded up
    c=F(1,2)*(F(1,n*n)-F(1,(n+1)**2)); r=N; E=F(0)
    for q in range(1,n+1): y=min(r,2*q*q); r-=y; E+=F(y,2*q*q)
    x=N*(1+E/c)/c; return Eup*((N-1)*F(isqrt(ceil(x*10**12))+1,10**6)/(Es-Eup)+1/c)
if __name__=='__main__':
    bad=0
    for k in range(int(sys.argv[2]),int(sys.argv[3])+1):
        N=NC+k; S2_,L0,p0=rule(N); m2=k%2; ok={}
        A=build(dets(k,m2,0,p0)); w,v=low(A); B=build(dets(k,m2,0,1-p0)); w2=eigh(B.astype(float)/ONE,subset_by_index=[0,0],eigvals_only=True)[0] if len(B) else 1e9
        e2=min(w[1] if len(w)>1 else 1e9,w2); Es=F(floor((min(e2,w[0]+.4)-3e-4)*1e5),10**5); Elo=F(floor((w[0]-2e-4)*1e5),10**5)
        u=np.rint(v[:,0]*2**20).astype(np.int64); dm=[len(A),len(B)]; ok['C0']=posdef(A,Elo); ctl=posdef(A,Elo+F(4,10**4)); ok['C1']=posdef(A,Es,u); del A; ok['C2']=posdef(B,Es); del B
        Eup=trial(k,S2_,L0,p0); ok['C3']=float(Es-Eup) if Eup is not None and Elo<Eup<Es else None
        ok['C4']=posdef(build(dets(k,S2_+1,0,p0)),Es); ok['C5']=posdef(build(dets(k,m2,L0+1,p0)),Es); good=all(x is not None for x in ok.values()); bad+=not good
        nx='none' if e2>1e8 else f'{e2-w[0]:.6f}'
        print(f"N={N} {'PROVED' if good else 'FAIL'}: 2S+1={S2_} L={L0} parity={p0}, E1 in [{float(Elo)},{float(Eup)}], every other level > {float(Es)}; next level (floating point) +{nx}; blocks {dm}; Z0={float(Z0(N,Eup,Es)):.3e}; int64 peak 2^{np.log2(float(PEAK)):.1f}; {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.0f} MB",flush=True)
        r=lambda x: 'refused' if x else 'ACCEPTED'
        print(f'CONTROL N={N} low: {r(ctl is None)}')
        for d,(a,b) in dict(wrongS=(S2_+2,L0),wrongL=(S2_,L0+1)).items():
            t=trial(k,a,b,p0); print(f'CONTROL N={N} {d}{" (no such state)" if t is None else ""}: {r(t is None or t>=Es)}',flush=True)
    print('RESULT ok' if not bad else 'FAIL')
