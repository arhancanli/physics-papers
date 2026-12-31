# Theorems B and C, two holes in the full shell n, N = n(n+1)(2n+1)/3 - 2: exact rational arithmetic only. LS-coupled basis, one matrix for every (S, L, parity);
# all square roots split off as a diagonal scaling, so the number of levels below a rational number is the inertia of a rational matrix (Sylvester).
# usage: two_holes.py CERTIFICATES n1 n2
# Controls: swap (one-body energies of the two highest subshells exchanged), noexch (no exchange), low (lower end of E1 raised above it), high (E* above the second level), wrongS, wrongL for every n;
# for n >= 6 also hundL (Hund's term claimed) and nomix (no mixing; for n = 4, 5 the ground block has one state and there is nothing to mix).
from math import floor,isqrt,ceil
import json
import sys,time,resource,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from integrals import Rk,radnorm,F
from math import factorial as f, floor, sqrt
from functools import lru_cache
import numpy as np
def tri(a,b,c): return F(f(a+b-c)*f(a-b+c)*f(-a+b+c),f(a+b+c+1))
def t3(a,k,c): g=(a+k+c)//2; return F((-1)**g*f(g),f(g-a)*f(g-k)*f(g-c))     # (a k c;000)/sqrt(tri)
def ok(a,k,c): return abs(a-c)<=k<=a+c and (a+k+c)%2==0
@lru_cache(None)
def slat(q1,a,q2,b): # exact interaction of a closed subshell b with one electron a: 2(2b+1)F0 - (2b+1) sum (a k b;000)^2 G^k
    n2=radnorm(q1,a)*radnorm(q2,b)
    return (2*(2*b+1)*Rk(0,q1,a,q1,a,q2,b,q2,b)-(2*b+1)*sum(tri(a,k,b)*t3(a,k,b)**2*Rk(k,q1,a,q2,b,q2,b,q1,a) for k in range(abs(a-b),a+b+1,2)))/n2
def direct(n,a,b,c,d,L):  # <(ab)L|1/r12|(cd)L> without sqrt(tri(abL)tri(cdL)(2a+1)(2b+1)(2c+1)(2d+1)/(radial norms))
    s=F(0)
    for k in range(max(abs(a-c),abs(b-d)),min(a+c,b+d)+1):
        if not(ok(a,k,c) and ok(b,k,d)): continue
        w=sum(F((-1)**t*f(t+1),f(t-a-b-L)*f(t-a-c-k)*f(t-d-b-k)*f(t-d-c-L)*f(a+b+c+d-t)*f(b+c+L+k-t)*f(a+d+L+k-t)) for t in range(max(a+b+L,a+c+k,d+b+k,d+c+L),min(a+b+c+d,b+c+L+k,a+d+L+k)+1))
        s+=(-1)**(c+b+L+a+b)*tri(a,k,c)*t3(a,k,c)*tri(b,k,d)*t3(b,k,d)*w*Rk(k,n,a,n,c,n,b,n,d)
    return s
def blocks(n,e,E0,sgn,dmg=''):   # pair of quasi-particles: E0 + sgn(e_a+e_b) + V ; returns {(2S+1,L,parity):(configs, rational matrix M, scale g)}: true matrix = g^(1/2) M g^(1/2)
    B={}
    for S in (0,1):
        for L in range(2*n-1):
            for p in (0,1):
                C=[(a,b) for a in range(n) for b in range(a,n) if (a+b)%2==p and b-a<=L<=a+b and (a!=b or (L+S)%2==0)]
                if not C: continue
                g=[(F(1,2) if a==b else F(1))*tri(a,b,L)*(2*a+1)*(2*b+1)/(radnorm(n,a)*radnorm(n,b)) for a,b in C]; m=len(C); M=[[F(0)]*m for _ in C]
                for i,(a,b) in enumerate(C):
                    for j,(c,d) in enumerate(C):
                        if j<i or (dmg=='nomix' and i!=j): continue
                        x=direct(n,a,b,c,d,L)+(0 if dmg=='noexch' else (-1)**(S+c+d-L)*direct(n,a,b,d,c,L)); M[i][j]=M[j][i]=x
                    M[i][i]+=(E0+sgn*(e[a]+e[b]))/g[i]
                B[2*S+1,L,p]=(C,M,g)
    return B
def negs(M,g,E):   # number of eigenvalues below E, exact LDL^T (no pivoting; a zero pivot stops)
    A=[[M[i][j]-(E/g[i] if i==j else 0) for j in range(i+1)] for i in range(len(g))]; c=0
    for k in range(len(g)):
        p=A[k][k]
        if p==0: raise SystemExit('zero pivot')
        c+=p<0
        for i in range(k+1,len(g)):
            if A[i][k]:
                r=A[i][k]/p
                for j in range(k+1,i+1): A[i][j]-=r*A[j][k]
    return c
def fl(M,g): return np.array([[float(M[i][j])*sqrt(float(g[i])*float(g[j])) for j in range(len(g))] for i in range(len(g))])
def setup(n,kind,dmg=''):
    top=n if kind=='hole' else n-1; sub=[(q,b) for q in range(1,top+1) for b in range(q)]
    e=[sum(slat(n,l,*x) for x in sub) for l in range(n)]; E0=sum((2*b+1)*slat(q,b,*x) for q,b in sub for x in sub)
    if dmg=='swap': e[-1],e[-2]=e[-2],e[-1]
    N=sum(2*q*q for q in range(1,top+1))+(-2 if kind=='hole' else 2)
    return N,e,E0,blocks(n,e,E0,-1 if kind=='hole' else 1,dmg)
def Z0(N,n,Eup,Es):  # Z_0 = Eup (K/(E*-Eup) + 1/c), K = (N-1) sqrt(N(1+|E0|/c)/c), rounded up
    c=(F(1,n*n)-F(1,(n+1)**2))/2; r=N; E=F(0)
    for q in range(1,n+1): k=min(r,2*q*q); r-=k; E+=F(k,2*q*q)
    x=N*(1+E/c)/c; K=(N-1)*F(isqrt(ceil(x*10**12))+1,10**6); return Eup*(K/(Es-Eup)+1/c)
CACHE={}
def check(c,dm):
    n=c['n']; key=(n,dm if dm in('swap','nomix','noexch') else '')
    if key not in CACHE:
        CACHE.clear() if key[1]=='' else None; CACHE[key]=setup(n,'hole',key[1])
    N,e,E0,B=CACHE[key]; G=tuple(c['term']); Hu=(3,2*n-3,0); Elo,Eup,Es,EH=(F(c[k]) for k in ('Elo','Eup','Es','EH')); E2=F(c['E2']) if c['E2'] else None
    if dm=='low': Elo+=F(1,10**7)
    if dm=='high': Es+=F(1,10**6)
    if dm=='hundL': G=Hu
    if dm=='wrongS': G=(4-G[0],G[1],G[2])
    if dm=='wrongL': G=(G[0],G[1]+1,G[2])
    if G not in B: return False,'(no such block)'
    T={}; T['subshell order']=all(e[i]<e[i+1] for i in range(n-1)); T['Elo']=negs(*B[G][1:],Elo)==0; T['Eup']=negs(*B[G][1:],Eup)==1; T['one below E*']=negs(*B[G][1:],Es)==1; T['another block below E*']=all(negs(*b[1:],Es)==0 for k,b in B.items() if k!=G)
    T['list of lowest levels']=all(negs(*B[a,b,p][1:],F(x))==0 for a,b,p,x in c['low']) and len(c['low'])==len(B); T['Hund block above EH']=negs(*B[Hu][1:],EH)==0
    if dm: 
        bad=[k for k,v in T.items() if not v]; return not bad,'('+', '.join(bad)+')'
    C,M,g=B[G]; i=C.index((n-1,n-1)); a=M[i][i]*g[i]; wt=F(1)
    if E2: T['second level of the block']=negs(M,g,E2)==1; wt=1-(a-Elo)/(E2-Elo)
    mean={}; cnt={}
    for k,(CC,MM,gg) in B.items():
        for j,x in enumerate(CC): w=k[0]*(2*k[1]+1); mean[x]=mean.get(x,0)+w*MM[j][j]*gg[j]; cnt[x]=cnt.get(x,0)+w
    mm=sorted((mean[x]/cnt[x],x) for x in mean); T['mean energy lowest for two holes in l=n-1']=mm[0][1]==(n-1,n-1); T['number of states']=sum(cnt.values())==n*n*(2*n*n-1)
    ok_=all(T.values()); return ok_,f"n={n} N={N} {'PROVED' if ok_ else 'REFUSED by: '+', '.join(k for k,v in T.items() if not v)}; term 2S+1={G[0]} L={G[1]} parity {G[2]} dimension {G[0]*(2*G[1]+1)}; E1 in [{float(Elo):.8f},{float(Eup):.8f}]; next level above +{float(Es-Eup):.3e}; Hund L={Hu[1]} above +{float(EH-Eup):.3e}; exception {G!=Hu and EH>Eup}; weight of two holes in l={n-1} >= {float(wt):.7f}; next mean energy +{float(mm[1][0]-mm[0][0]):.3f}; blocks {len(B)}, largest {max(len(b[0]) for b in B.values())}, states {sum(cnt.values())}; Z0 {float(Z0(N,n,Eup,Es)):.3e}"
if __name__=='__main__':
    bad=0; n1,n2=int(sys.argv[2]),int(sys.argv[3])
    for l in open(sys.argv[1]):
        c=json.loads(l); n=c['n']
        if not n1<=n<=n2: continue
        t0=time.time(); r,txt=check(c,''); bad+=not r; print(txt+f"; {time.time()-t0:.0f} s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.0f} MB",flush=True)
        for dm in ('swap','noexch','low','high','wrongS','wrongL')+(('hundL','nomix') if n>5 else ()):
            r,txt=check(c,dm); print(f"CONTROL n={n} {dm} {txt}: {'ACCEPTED' if r else 'refused'}",flush=True)
    print('RESULT ok' if not bad else 'FAIL')
