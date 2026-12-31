# Three holes in the full shell n (N = 107 for n = 5, N = 179 for n = 6): determinants of the holes, exact rational integrals with the square roots split off,
# rounded to 2^-52 with proved error; positivity by an integer Cholesky residual, every 64-bit step guarded by an explicit bound (big()).
# usage: three_holes.py n FILE : makes the certificate; three_holes.py n FILE check : checks it; with swap|swap02|low|high|wrongS|wrongL|hundL|overflow in place of check: a damaged run that must be refused
import sys,os,time,resource; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
import numpy as np
from itertools import combinations
from math import isqrt,floor
from scipy.linalg import eigh
from two_holes import tri,t3,ok,slat,Rk,radnorm,F,f
n=int(sys.argv[1]); FILE=sys.argv[2]; dmg=sys.argv[3] if len(sys.argv)>3 else ''; Q=56 if dmg=='overflow' else 52; ONE=1<<Q; import json; PEAK=0
def big(*x):   # all listed bounds together must stay below 2^62: then no sum or shift can leave int64
    global PEAK; s=sum(int(y) for y in x); PEAK=max(PEAK,s)
    if s>=1<<62: raise SystemExit('int64 bound exceeded: no certificate')
ORB=[(l,m) for l in range(n) for m in range(-l,l+1)]; no=len(ORB); ERR=40
def rnd(x): return (2*x.numerator*ONE+x.denominator)//(2*x.denominator)
def rndsqrt(x,y2): r=x*x*y2; v=isqrt((r.numerator<<(2*Q))//r.denominator); return v if x>0 else -v
from functools import lru_cache
@lru_cache(None)
def s3(l,k,l2,m,m2): # rational part of c^k(lm,l2m2): sqrt((2l+1)(2l2+1)(l+-m)!(l2+-m2)!(k+-q)!) split off
    q=m-m2
    if abs(q)>k: return F(0)
    s=sum(F((-1)**t,f(t)*f(l2-k+t-m)*f(l2-l+t-q)*f(l+k-l2-t)*f(l-t+m)*f(k-t+q)) for t in range(max(0,k-l2+m,l-l2+q),min(l+k-l2,l+m,k+q)+1))
    return (-1)**((m+l-k-m2)%2)*tri(l,k,l2)*t3(l,k,l2)*s
def V(a,b,c,d):
    (la,ma),(lb,mb),(lc,mc),(ld,md)=a,b,c,d; s=F(0); q=ma-mc
    for k in range(max(abs(la-lc),abs(lb-ld),abs(q)),min(la+lc,lb+ld)+1):
        if ok(la,k,lc) and ok(lb,k,ld): s+=s3(la,k,lc,ma,mc)*s3(ld,k,lb,md,mb)*f(k+q)*f(k-q)*Rk(k,n,la,n,lc,n,lb,n,ld)
    return s
fac={a:(2*a[0]+1)*f(a[0]+a[1])*f(a[0]-a[1])/radnorm(n,a[0]) for a in ORB}
t0=time.time(); W={}
for c in range(no):
    for d in range(no):
        L=[]
        for a in range(no):
            for b in range(no):
                if ORB[a][1]+ORB[b][1]==ORB[c][1]+ORB[d][1] and sum(ORB[x][0] for x in (a,b,c,d))%2==0:
                    if dmg=='nomix' and sorted((ORB[a][0],ORB[b][0]))!=sorted((ORB[c][0],ORB[d][0])): continue
                    x=V(ORB[a],ORB[b],ORB[c],ORB[d])
                    if x: L.append((a,b,rndsqrt(x,fac[ORB[a]]*fac[ORB[b]]*fac[ORB[c]]*fac[ORB[d]])))
        W[c,d]=L
s3.cache_clear(); sub=[(q,b) for q in range(1,n+1) for b in range(q)]; e=[sum(slat(n,l,*x) for x in sub) for l in range(n)]; EF=sum((2*b+1)*slat(q,b,*x) for q,b in sub for x in sub)
if dmg=='swap': e[-1],e[-2]=e[-2],e[-1]
if dmg=='swap02': e[-1],e[0]=e[0],e[-1]
eI=[rnd(-x) for x in e]; E0=rnd(EF)
def mem():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if r>280: raise SystemExit(f'STOP {r:.0f} MB')
    return r
def dets(ms2,ML,par):
    nu=(3+ms2)//2; R=[]
    for u in combinations(range(no),nu):
        for d in combinations(range(no),3-nu):
            o=u+d
            if sum(ORB[x][1] for x in o)==ML and sum(ORB[x][0] for x in o)%2==par: R.append(tuple(u)+tuple(x+no for x in d))
    return R
def build(D):   # entries differ from 2^52*true by at most ERR (3 pairs, direct and exchange, error <= 1 each; 3 one-body terms; constant)
    big(abs(E0),3*max(map(abs,eI)),6*max(abs(x[2]) for v in W.values() for x in v)); ix={d:i for i,d in enumerate(D)}; A=np.zeros((len(D),)*2,dtype=np.int64)
    for j,d in enumerate(D):
        A[j,j]+=E0+sum(eI[ORB[p%no][0]] for p in d)
        for x,y in ((0,1),(0,2),(1,2)):
            p,q=d[x],d[y]; z=d[3-x-y]; s0=x+y-1
            for a,b,w in W[p%no,q%no]:
                r=a+p//no*no; s=b+q//no*no
                if r==s or r==z or s==z: continue
                o=sorted((r,s,z)); g=s0+o.index(r)+o.index(s)-1+(r>s); A[ix[tuple(o)],j]+=-w if g&1 else w
    if len(D)>1 and abs(A-A.T).max()>8: raise SystemExit('not symmetric')
    return np.tril(A)+np.tril(A,-1).T
def posdef(A,E,tau,u=None):  # proves matrix - E > 0 (or matrix + 64 u u^T - E > 0): B = R + C C^T exactly in integers, R diagonally dominant beyond all rounding errors
    m=len(A)
    if m==0: return float('inf')
    mx=lambda Y: abs(Y).max(); big(mx(A),abs(rnd(E))+1,0 if u is None else int(mx(u))**2<<(Q-34)); B=A.copy(); B[np.diag_indices(m)]-=rnd(E)+1
    if u is not None: B+=np.outer(u,u)*(1<<(Q-40+6))
    X=B.astype(float)/ONE; X[np.diag_indices(m)]-=tau
    try: C=np.tril(np.linalg.cholesky(X))
    except np.linalg.LinAlgError: return None
    del X; I=np.rint(C*2**26).astype(np.int64); del C; I1=(I+(1<<13))>>14; I0=I-(I1<<14); del I
    if max(abs(I1).max(),abs(I0).max())>1<<19 or m>1<<13: raise SystemExit('split too large')  # products < 2^38, sums < 2^51: exact in double
    f1=I1.astype(float); f0=I0.astype(float); del I1,I0; T=f1@f1.T; big(mx(B),int(mx(T))<<28); B-=T.astype(np.int64)<<28; T=f1@f0.T; big(mx(B),int(mx(T))<<15); T=T.astype(np.int64)<<14; B-=T; B-=T.T; T=f0@f0.T; big(mx(B),mx(T)); B-=T.astype(np.int64); del T; big(m*int(mx(B)),m*(ERR+1)); mem()
    dg=np.diag(B).copy(); mg=int((dg-(abs(B).sum(1)-abs(dg))).min())-m*(ERR+1); return mg/ONE if mg>0 else None
l=n-1; LH=3*l-3; pr=(3*l)%2; N=n*(n+1)*(2*n+1)//3-3; print(f'N={N} three holes, n={n}, {dmg} integrals {time.time()-t0:.0f}s',flush=True)
A=build(dets(1,0,pr)); w,v=eigh(A/ONE,subset_by_index=[0,3]); B=build(dets(1,0,1-pr)); w2=eigh(B/ONE,subset_by_index=[0,0],eigvals_only=True)[0]
lo={M:eigh(build(dets(3,M,pr))/ONE,subset_by_index=[0,0],eigvals_only=True)[0] for M in range(0,LH+1)}; e0=w[0]
S2=3 if abs(lo[0]-e0)<1e-9 else 1; Lg=max(M for M in range(LH+1) if abs((lo[M] if S2==3 else eigh(build(dets(1,M,pr))/ONE,subset_by_index=[0,0],eigvals_only=True)[0])-e0)<1e-9)
gap=min(w[1],w2)-e0; den=10**12; q=lambda x: F(floor(x*den),den)
if not dmg: json.dump(dict(n=n,N=N,S2=S2,L=Lg,par=pr,Elo=str(q(e0-2e-5)),Es=str(q(e0+.9*gap)),tau=gap*.05,EH=str(q(lo[LH]-1e-5))),open(FILE,'w'))
c=json.load(open(FILE)); S2,Lg,pr,Elo,Es,tau,EH=c['S2'],c['L'],c['par'],F(c['Elo']),F(c['Es']),c['tau'],F(c['EH'])
if dmg=='wrongL': Lg+=1
if dmg=='wrongS': S2=4-S2
if dmg=='hundL': Lg=LH
if dmg=='low': Elo+=F(4,10**5)
if dmg=='high': Es=q(w[1]+.05*gap)
u=np.rint(v[:,0]*2**20).astype(np.int64); R={}
R['C0 none below Elo, same parity']=posdef(A,Elo,1.5e-5); R['C1 same parity, at most one below E*']=posdef(A,Es,tau,u); R['C2 other parity, none']=posdef(B,Es,tau); dm=[len(A),len(B)]; del A,B
DG=dets(S2,Lg,pr)
if not DG: print(f'   REFUSED: no state with 2M_S={S2}, M_L={Lg} exists'); raise SystemExit(0)
G=build(DG); dm.append(len(G)); g=eigh(G/ONE,subset_by_index=[0,0])[1][:,0]; z=[int(x) for x in np.rint(g*2**22)]; zz=sum(x*x for x in z); nz=[i for i,x in enumerate(z) if x]
Eup=F(sum(z[i]*int(G[i,j])*z[j] for i in nz for j in nz),zz*ONE)+F((ERR+1)*len(z),ONE); Eup=F(-((-Eup.numerator*den)//Eup.denominator),den); R[f'C3 trial state 2M_S={S2} M_L={Lg}']=float(Es-Eup) if Eup<Es else None; del G
X=build(dets(1,Lg+1,pr)); R[f'C5 none with M_L={Lg+1}']=posdef(X,Es,tau); dm.append(len(X)); del X
R['C4 none with larger spin']=float('inf') if S2==3 else posdef(build(dets(3,0,pr)),Es,tau)
if Lg!=LH: X=build(dets(3,LH,pr)); R[f'CH Hund sector 2M_S=3 M_L={LH} above EH']=posdef(X,EH,5e-6); dm.append(len(X)); R['EH>Eup']=float(EH-Eup) if EH>Eup else None
from two_holes import Z0
print(f'   levels 2M_S=1 M_L=0: '+' '.join(f'{x:.10f}' for x in w)+f'; other parity {w2:.10f}; 2M_S=3, lowest by M_L minus ground: '+' '.join(f'{M}:{x-e0:.2e}' for M,x in lo.items())) if dmg in ('','check') else None
print(f'   {"PROVED" if all(x is not None for x in R.values()) else "REFUSED by "+", ".join(k for k,x in R.items() if x is None)}: 2S+1={S2+1} L={Lg} parity={pr} (dimension {(S2+1)*(2*Lg+1)}), E1 in [{float(Elo):.10f},{float(Eup):.10f}], all other levels above E*={float(Es):.10f}; Hund 2S+1=4 L={LH} above {float(EH):.10f}; exception {(S2,Lg)!=(3,LH)}; block sizes {dm}; int64 peak 2^{np.log2(float(PEAK)):.1f}; Z0 {float(Z0(N,n,Eup,Es)) if Eup<Es else 0:.3e}')
if dmg in ('','check'): print('   '+'; '.join(f'{k}: {x if x is None else format(x,".2e")}' for k,x in R.items())+f'; {time.time()-t0:.0f}s {mem():.0f}MB',flush=True)
