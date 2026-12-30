#!/usr/bin/env python3
"""Program 2 (independent of program 1: spherical waves, relative coordinates, SU(3) branching, oscillator sums)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

import numpy as np, math, itertools
from scipy.integrate import quad
from scipy.special import eval_genlaguerre, gamma
bad=0
def ok(n,c):
    global bad; print(("PASS " if c else "FAIL ")+n); bad+=(not c)
def R2(n,l,r):   # radial probability density of the oscillator state with n nodes
    N=2*math.factorial(n)/gamma(n+l+1.5); return N*r**(2*l+2)*np.exp(-r*r)*eval_genlaguerre(n,l+.5,r*r)**2
def me(v,n,l): return quad(lambda r:v(math.sqrt(2)*r)*R2(n,l,r),0,14,limit=400,epsabs=1e-13)[0]
pots={'gauss 1':lambda r:math.exp(-r*r),'gauss .5':lambda r:math.exp(-r*r/2),'yukawa':lambda r:math.exp(-r)/r if r>0 else 0,'exp':lambda r:math.exp(-r),'r^4':lambda r:r**4,'r^2':lambda r:r*r,'1/(1+r^2)':lambda r:1/(1+r*r),
      'flat top 1/(1+e^{4(r-1.5)}) (control)':lambda r:1/(1+math.exp(4*(r-1.5)))}
print("--- pair energies in p^2 from relative motion: V0=(2s+1s)/2, V2=(1d+1s)/2, V1=1p")
D={}
for k,v in pots.items():
    s1,s2,p1,d1=me(v,0,0),me(v,1,0),me(v,0,1),me(v,0,2); V0,V2,V1=(s1+s2)/2,(s1+d1)/2,p1; d=s1-2*p1+d1; D[k]=d
    b=((2*V0+V2)/3-V1)/2; c=(V2-V0)/3
    ok(f"{k}: D={d:.8f}; beta-D/2={b-d/2:.1e}, gamma+D/4={c+d/4:.1e}, V0-V2-3D/4={V0-V2-.75*d:.1e}",max(abs(b-d/2),abs(c+d/4),abs(V0-V2-.75*d))<1e-9*(1+abs(d)))
ok("D>0 for the mixtures of Gauss functions, D=0 for r^2, D=8 for r^4",all(D[k]>0 for k in ('gauss 1','gauss .5','yukawa','exp','1/(1+r^2)')) and abs(D['r^2'])<1e-9 and abs(D['r^4']-8)<1e-8)
mu=2.; ok(f"closed form D=mu^2 (1+mu)^(-7/2), mu=2 lam: {mu**2*(1+mu)**-3.5:.10f} against {D['gauss 1']:.10f}",abs(mu**2*(1+mu)**-3.5-D['gauss 1'])<1e-9)
print("--- levels 4C - L(L+1) from Young diagrams and SU(3) -> SO(3) branching; dimension check")
def dimSU4(f):   # flavour diagram = conjugate of the space diagram
    g=[sum(1 for x in f if x>i) for i in range(4)]; r=1
    for i in range(4):
        for j in range(i+1,4): r*= (g[i]-g[j]+j-i)/(j-i)
    return round(r),g
def branch(l,m):
    if l<m: l,m=m,l
    out=[]
    for K in range(m,-1,-2):
        out+= list(range(l,-1,-2)) if K==0 else list(range(K,K+l+1))
    return out
def S0T0(g):   # number of S=T=0 in the SU(4) irrep with diagram g : by weights
    # character by semistandard tableaux of 4 letters (spin, isospin)=(+-,+-)
    from collections import Counter
    W=Counter()
    def fill(row,tab):
        if row==4 or g[row]==0:
            f=[x for r in tab for x in r]; W[sum(1 if x in(0,1) else -1 for x in f),sum(1 if x in(0,2) else -1 for x in f)]+=1; return
        for r in itertools.combinations_with_replacement(range(4),g[row]):
            if row==0 or all(tab[-1][i]<r[i] for i in range(g[row])): fill(row+1,tab+[r])
    fill(0,[])
    return W[0,0]-W[2,0]-W[0,2]+W[2,2]
for n in (4,8):
    lev=[];tot=0
    for f in [(a,b,n-a-b) for a in range(5) for b in range(a+1) if 0<=n-a-b<=b]:
        C=sum(j-i for i,x in enumerate(f) for j in range(x)); d,g=dimSU4(f); Ls=branch(f[0]-f[1],f[1]-f[2])
        tot+=d*sum(2*L+1 for L in Ls); lev+=[(4*C-L*(L+1),L,f,S0T0(g)) for L in Ls]
    lev.sort(reverse=True); st=[(lev[0][0]-x[0],x[1]) for x in lev if x[3]]
    ok(f"n={n}: {tot} states = C(12,{n}) = {math.comb(12,n)}; S=T=0 levels (energy, L): {st}; next level of the whole system: L={lev[1][1]} at {lev[0][0]-lev[1][0]}, first other diagram at {min(lev[0][0]-x[0] for x in lev if x[2]!=lev[0][2])}",tot==math.comb(12,n) and st==[(0,0),(6,2),(20,4),(24,0),(30,2)])
print("--- 2 hbar omega part of V|L=4,M=4> for A=8, exp(-(xi-xj)^2), by an oscillator sum over excited states")
x,w=np.polynomial.hermite.hermgauss(60); NQ=4
h=[np.pi**-.25*np.ones_like(x),math.sqrt(2)*x*np.pi**-.25]
for n in range(2,NQ): h.append(math.sqrt(2/n)*x*h[-1]-math.sqrt((n-1)/n)*h[-2])
h=np.array(h); K=np.exp(-np.subtract.outer(x,x)**2)*np.outer(w,w); P=np.einsum('ax,cx->acx',h,h).reshape(NQ*NQ,-1); T=(P@K@P.T).reshape(NQ,NQ,NQ,NQ)   # T[a c b d]
orb=[o for N in range(4) for o in itertools.product(range(N,-1,-1),repeat=3) if sum(o)==N]; O=np.array(orb); no=len(orb); q=O.sum(1)
V=np.ones((no,)*4)
for k in range(3): V=V*T[np.ix_(O[:,k],O[:,k],O[:,k],O[:,k])]     # V[a,c,b,d]=<ab|v|cd>
V=V.transpose(0,2,1,3)
U=np.eye(no,dtype=complex); i1,i2=orb.index((1,0,0)),orb.index((0,1,0)); U[:,i1]=0;U[:,i2]=0
U[i1,i1]=U[i2,i1]=1/math.sqrt(2); U[i2,i1]=1j/math.sqrt(2); U[i1,i2]=1/math.sqrt(2); U[i2,i2]=-1j/math.sqrt(2)
occ=[orb.index((0,0,0)),i1]; Vo=np.einsum('abcd,ci,dj->abij',V,U[:,occ],U[:,occ]); Vo=np.einsum('abij,ax,by->xyij',Vo,U.conj(),U.conj())
un=[a for a in range(no) if a not in occ]; h1=0
for i in range(2):
    for a in un:
        if q[a]-q[occ[i]]==2: h1+=4*abs(sum(4*Vo[a,occ[j],i,j]-Vo[a,occ[j],j,i] for j in range(2)))**2   # 4 species
h2=0
for a in un:
    for b in un:
        for i in range(2):
            for j in range(2):
                if q[a]+q[b]-q[occ[i]]-q[occ[j]]==2:
                    D_,X_=Vo[a,b,i,j],Vo[a,b,j,i]
                    # ordered pairs of particles: 16 species pairs for the direct term, 4 equal ones for exchange; factor 1/2 for i<->j,a<->b
                    h2+=0.5*(16*abs(D_)**2-4*(D_*X_.conjugate()).real)
ok(f"one-pair part {h1:.8f} + two-pair part {h2:.8f} = {h1+h2:.8f} (program weak_well: 1.2431032)",abs(h1+h2-1.2431032)<2e-7)
print("--- A=20, deep limit r^4: constants of the round 2s^4 argument")
def r4(N,l): return .5*(3*(N+1.5)**2-l*(l+1)+.75)
ok(f"<r^4> 2s, 1d: {r4(2,0)}, {r4(2,2)} ; by integrals {me(lambda r:(r/math.sqrt(2))**4,1,0):.6f}, {me(lambda r:(r/math.sqrt(2))**4,0,2):.6f}",r4(2,0)-r4(2,2)==3)
def tabp(e):
    K_=np.subtract.outer(x,x)**e*np.outer(w,w); P_=np.einsum('ax,cx->acx',h,h).reshape(NQ*NQ,-1); return (P_@K_@P_.T).reshape(NQ,NQ,NQ,NQ)
t0,t2,t4=tabp(0),tabp(2),tabp(4); R=np.zeros((10,)*4); o10=O[:10]
for e in range(3):
    for f in range(3):
        X=1.
        for k in range(3):
            t=t4 if e==f==k else (t2 if e!=f and k in (e,f) else t0); X=X*t[np.ix_(o10[:,k],o10[:,k],o10[:,k],o10[:,k])]
        R=R+X
R=R.transpose(0,2,1,3); U_=(4*np.einsum('acbc->ab',R[:,:4][:,:,:,:4])-np.einsum('accb->ab',R[:,:4][:,:,:4,:]))[4:,4:]
S2=np.array([1. if max(q_)==2 else 0. for q_ in o10[4:]])/math.sqrt(3); ew=np.linalg.eigvalsh(U_)
ok(f"field of the 16 core nucleons on the sd shell: 1d {ew[:5].round(9)}, 2s {ew[5]:.9f}, eigenvector 2s {abs(S2@U_@S2-ew[5])<1e-8}",np.allclose(ew,[818]*5+[875]) and abs(S2@U_@S2-875)<1e-8)
Rv=R[4:,4:,4:,4:]; rng=np.random.default_rng(3); E_=lambda u:(4*(u.conj()@U_@u)+6*np.einsum('a,b,abcd,c,d',u.conj(),u.conj(),Rv,u,u,optimize=True)).real
Es=E_(S2.astype(complex)); worst=9e9
for i in range(4000):
    u=rng.normal(size=6)+1j*rng.normal(size=6)*(i%2); u=u/np.linalg.norm(u); u=u+S2*rng.choice([0,1,3,10]); u=u/np.linalg.norm(u); p_=abs(S2@u)**2
    if 1-p_>1e-9: worst=min(worst,(Es-E_(u))/(1-p_))
zz=np.zeros(6); zz[[i for i,q_ in enumerate(o10[4:]) if tuple(q_)==(0,0,2)][0]]=1
ok(f"four nucleons in one sd orbital u: [E(2s)-E(u)]/(1-|<2s|u>|^2) >= {worst:.4f} on 4000 samples (proved: >= 72); z^2 orbital: {(Es-E_(zz.astype(complex)))*1.5:.4f}",worst>72)
print("RESULT","ALL PASS" if bad==0 else f"{bad} FAIL")
