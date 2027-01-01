# Floating point, not part of the proof. N = 12: in every block with several levels the matrix of V_1 (sum of Z Z) is compared with the formulas of the paper:
# the first order must be a multiple of the identity, and the splitting in second order must agree with h_X - h_Y. The matrices of H_0 and V_1 are built
# directly from the spin operators in the sectors of momentum and parity. usage: perturbation_check.py 12
import sys, itertools, math, numpy as np
from collections import defaultdict
N=int(sys.argv[1]); J,gam,D,h=0.37,0.41,0.23,0.291
def build(N,P,par,De):   # H at g=0 in sector momentum 2 pi P/N, parity of number of down spins
    reps={}; st=[]
    def rot(x,r): return ((x<<r)|(x>>(N-r)))&((1<<N)-1)
    for x in range(1<<N):
        if bin(x).count('1')%2!=par: continue
        o=[rot(x,r) for r in range(N)]
        if min(o)!=x: continue
        per=next(r for r in range(1,N+1) if rot(x,r)==x)
        if P*per%N: continue
        reps[x]=(len(st),per); st.append(x)
    M=np.zeros((len(st),len(st)),complex)
    for x in st:
        i,per=reps[x]; z=[1-2*(x>>j&1) for j in range(N)]
        M[i,i]+=h*sum(z)+De*sum(z[j]*z[(j+1)%N] for j in range(N))
        for j in range(N):
            k=(j+1)%N; a,b=z[j],z[k]; y=x^(1<<j)^(1<<k)
            # XX:1, YY: -a*b ; XY-YX: X|z>=|-z>, Y|z>= i z|-z>
            amp=(J+gam)+(J-gam)*(-a*b)+D*(1j*b-1j*a)
            if amp==0: continue
            r=min(range(N),key=lambda r:rot(y,r)); rep=rot(y,r)
            if rep not in reps: continue
            jn,pn=reps[rep]; M[jn,i]+=amp*math.sqrt(per/pn)*np.exp(2j*math.pi*P*r/N)
    assert np.abs(M-M.conj().T).max()<1e-12; return M
def formula():
    c=lambda j:math.cos(math.pi*j/N); s=lambda j:math.sin(math.pi*j/N); L={};F={}
    for j in range(2*N):
        A=4*J*c(j)-2*h;B=4*gam*s(j)
        if j%N==0: L[j]=A;F[j]=0.
        else: L[j]=math.hypot(A,B);F[j]=.5*math.atan2(B,A)
    PERM=[(round(np.linalg.det(np.eye(4)[list(q)])),q) for q in itertools.permutations(range(4))]
    res=[]
    for o in (0,1):
        lab=[j for j in range(2*N) if j%2==o]; blk=defaultdict(list)
        for occ in itertools.product((0,1),repeat=N):
            if sum(occ)%2==o: continue
            n=dict(zip(lab,occ)); v=tuple(n[j]+n[(-j)%(2*N)]-1 for j in lab if j<=N); U=round(sum(s(j)*n[j] for j in lab),8); P=sum(j*n[j] for j in lab)%(2*N)
            blk[v,U,P].append(n)
        cache={}
        for (v,U,P),B in blk.items():
            if len(B)<2: continue
            hs=[];E0=None
            for n in B:
                r=0
                for cc in itertools.combinations(lab,4):
                    sg=[2*n[j]-1 for j in cc]
                    if sum(a*j for a,j in zip(sg,cc))%(2*N): continue
                    S=sum(a*s(j) for a,j in zip(sg,cc))
                    if abs(S)<1e-9: continue
                    key=(cc,tuple(sg))
                    if key not in cache:
                        k=[a*j for a,j in zip(sg,cc)];f=0
                        ph=[F[j]*a for a,j in zip(sg,cc)]
                        for e,(a,b,x,y) in PERM: f+=e*sg[b]*sg[y]*np.exp(1j*math.pi*(k[x]+k[y])/N)*np.exp(1j*(ph[a]-ph[b]+ph[x]-ph[y]))
                        cache[key]=abs(f/N)**2
                    r+=cache[key]/(sum(a*L[j] for a,j in zip(sg,cc))+4*D*S)
                hs.append(r)
            vac=sum(L[j]*(-.5) for j in lab)
            E=vac+sum((L[j]+4*D*s(j))*n[j] for j in lab); res.append((o,P//2,E,sorted(hs)))
    return res
res=formula(); print('N',N,'blocks with several levels',len(res),'pairs',sum(len(r[3])*(len(r[3])-1)//2 for r in res))
de=4e-3; mx=0; cnt=0; cache={}
def wed(P,par):
    if (P,par) not in cache:
        M0=build(N,P,par,0.); M1=(build(N,P,par,1.)-M0); cache[P,par]=(M0,M1)
    return cache[P,par]
ok=0
for o,P,E,hs in res[:60]:
    par=1-o                     # grid I: odd number of particles; particle = down spin
    best=None
    for Q in ((P)%N,(-P)%N):    # orientation of momentum
        M0,M1=wed(Q,par); w0,V=np.linalg.eigh(M0); idx=np.where(abs(w0-E)<1e-8)[0]
        if len(idx)!=len(hs): continue
        V0=V[:,idx]; m=V0.conj().T@M1@V0; e1=np.trace(m).real/len(hs); off=np.abs(m-e1*np.eye(len(hs))).max()
        rest=np.setdiff1d(np.arange(len(w0)),idx); A=V[:,rest].conj().T@M1@V0; W=(A.conj().T/(E-w0[rest]))@A; w=np.linalg.eigvalsh(W)
        d=max(abs((w[i]-w[0])-(hs[i]-hs[0])) for i in range(len(hs)))
        best=(off,d) if best is None or d<best[1] else best
    if best is None: print('not found',o,P,E); continue
    ok+=1; mx=max(mx,best[1]); cnt=max(cnt,best[0])
print('blocks compared',ok,'largest first-order non-scalar part',cnt,'largest difference between the second-order splitting of the matrix and the formula',mx)
