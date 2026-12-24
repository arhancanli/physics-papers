"""Second program for the flip inequality, written separately from path_weights.py: many-body matrices, no determinants.
(A) Lemma 5 for chains of 2 and 3 sites with random parameters and up to 6 kinks. (B) The spin factors of Section 9:
they factorise over loops that do not cross (Lemma 14); control: for two crossing loops they do not."""
import itertools
import numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(7)
# (A) Jordan-Wigner fermions, m sites, 2 spins
def ferm(M):
    a=[]; Z=np.diag([1.,-1.]); s=np.array([[0,1.],[0,0]]); I=np.eye(2)
    for i in range(M):
        x=np.eye(1)
        for j in range(M): x=np.kron(x, Z if j<i else (s if j==i else I))
        a.append(x)
    return a
def W(kinks,s0,beta,ops,m):
    Hp,Hm,F_du,F_ud=ops   # F_du: spin + -> -  electrons a*_up a_dn
    times=[0]+list(kinks)+[beta]; M=np.eye(4**m); sg=s0
    for i in range(len(times)-1):
        M=expm(-(times[i+1]-times[i])*(Hp if sg>0 else Hm))@M
        if i<len(times)-2: M=(F_du if sg>0 else F_ud)@M; sg=-sg
    return np.trace(M)
for m,cases in ((2,250),(3,40)):
    a=ferm(2*m); up=a[:m]; dn=a[m:]; worst=1e9; best=0; neg=0
    for _ in range(cases):
        t0=rng.choice([1,2**.5]); J=rng.uniform(.2,5); EF=rng.uniform(-1.5,1.5); beta=rng.uniform(1,7); u=rng.uniform(-1,1)
        H=sum(sum(-(t0 if j==0 else 1)*(c[j].T@c[j+1]+c[j+1].T@c[j]) for j in range(m-1))-EF*sum(x.T@x for x in c)+u*c[-1].T@c[-1] for c in (up,dn))
        sz=.5*(up[0].T@up[0]-dn[0].T@dn[0]); X=up[0].T@dn[0]; ops=(H+J/2*sz,H-J/2*sz,X,X.T)
        K=list(np.sort(rng.uniform(0,beta,2*rng.integers(0,4)))); s0=rng.choice([1,-1]); t=np.sort(rng.uniform(0,beta,2))
        w1=W(sorted(K+list(t)),s0,beta,ops,m); w0=W(K,s0,beta,ops,m); r1=W(list(t),1,beta,ops,m); r0=W([],1,beta,ops,m)
        neg+=(min(w1,w0,r1,r0)<=0); q=w1/w0/(r1/r0); worst=min(worst,q); best=max(best,q)
    print("A: sites %d cases %d non-positive weights %d smallest ratio %.6f largest %.2f"%(m,cases,neg,worst,best)); assert neg==0 and worst>1-1e-9
# (B)
S=[np.array([[0,1],[1,0]])/2,np.array([[0,-1j],[1j,0]])/2,np.array([[1,0],[0,-1]])/2]
def Phi(word):  # word: cyclic sequence of loop labels in time order; vertices of a loop are traced in a random but fixed cyclic order
    labs=sorted(set(word)); pos={l:[i for i,x in enumerate(word) if x==l] for l in labs}
    tot=0
    for c in itertools.product(range(3),repeat=len(word)):
        M=np.eye(2,dtype=complex)
        for x in c: M=S[x]@M
        z=np.trace(M)/2
        if abs(z)<1e-15: continue
        for l in labs:
            Q=np.eye(2,dtype=complex)
            for i in pos[l]: Q=S[c[i]]@Q
            z*=np.trace(Q)
        tot+=z
    return tot
non=[abs(Phi(w)-np.prod([Phi(x) for x in p])) for w,p in (("abba",("aa","bb")),("abbcca",("aa","bb","cc")),("abccba",("aa","bb","cc")),("aabcbc",("aa","bcbc")))]
cr=abs(Phi("abab")-Phi("aa")*Phi("bb"))
print("B: loops that do not cross, largest deviation %.1e ; control, two crossing loops: deviation %.4f"%(max(non),cr)); assert max(non)<1e-12 and cr>0.1
print("RESULT OK")
