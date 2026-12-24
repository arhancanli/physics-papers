# Ingredients of the proof, exact and numerical: Lemma 3.2 (kernel), the one-link integral formula (6.8), bound (a1) of Lemma 6.1
import numpy as np, itertools
from fractions import Fraction as F
from math import factorial as f, prod
# (1) kernel e^{hop - c M_x theta(M_x)} on the 64-dimensional site algebra: Gram matrix sum_k (-c)^k/k! L^k (L^k)^T, L = multiplication by M = sum_a psibar_a psi_a
n=6; dim=64 # generators 0..5 = psibar_1,psi_1,psibar_2,psi_2,psibar_3,psi_3 ; basis = ordered subsets
def mul_gen(g): # left multiplication by generator g
    A=np.zeros((dim,dim),dtype=int)
    for s in range(dim):
        if not s>>g&1: A[s|1<<g,s]=(-1)**bin(s&((1<<g)-1)).count('1')
    return A
G=[mul_gen(g) for g in range(n)]; L=sum(G[2*a]@G[2*a+1] for a in range(3))
c=F(1,3); K=np.array([[F(0)]*dim]*dim,dtype=object); P=np.eye(dim,dtype=int)
for k in range(4): K=K+(P@P.T)*((-c)**k/f(k)); P=L@P
ev=np.linalg.eigvalsh(K.astype(float)); K2=np.zeros((dim,dim)); P=np.eye(dim,dtype=int)
for k in range(4): K2=K2+(P@P.T)*((-.34)**k/f(k)); P=L@P
print("(1) smallest eigenvalue at c=1/3: %.2e (distinct: %s); at c=0.34: %.3f"%(ev[0],sorted(set(np.round(ev,6))),np.linalg.eigvalsh(K2)[0]))
S=set(); 
for tj in range(1,4):
    for m in range(1,tj+1): S.add(sum((-c)**k/f(k)*prod([(m-i)*(tj-m+1+i) for i in range(k)]) for k in range(m+1)))
print("    formula:",sorted(str(x) for x in S), "all >=0:",all(x>=0 for x in S)); assert ev[0]>-1e-12 and min(S)>=0
# (2) expansion of Phi: exact comparison at J=x*1 with multiplicities of SU(3), and at rank one with E|U_11|^{2k}=2 k!/(k+2)!
rep=[{(0,0):1}]
for _ in range(24):
    d={}
    for (p,q),m in rep[-1].items():
        for r in ((p+1,q),(p-1,q+1),(p,q-1),(p,q+1),(p+1,q-1),(p-1,q)):
            if min(r)>=0: d[r]=d.get(r,0)+m
    rep.append(d)
co=lambda j,k,l,m:F(2,f(j+2*k+3*l+m+2)*f(k+2*l+m+1)*f(j)*f(k)*f(l)*f(m))
for N in range(25):
    s=F(0)
    for l in range(N//6+1):
        for k in range((N-6*l)//4+1):
            for m in range((N-6*l-4*k)//3+1):
                r=N-6*l-4*k-3*m
                if r%2==0: s+=co(r//2,k,l,m)*3**(r//2)*3**k*2**m
    assert s==F(rep[N].get((0,0),0),f(N)),N
assert all(co(k,0,0,0)==F(2*f(k),f(k+2))/f(k)**2 for k in range(12)); print("(2) expansion of Phi agrees exactly to order 24 on multiples of 1 and to order 24 on rank one")
rng=np.random.default_rng(2); z=rng.normal(size=(200000,3,3))+1j*rng.normal(size=(200000,3,3)); q,r=np.linalg.qr(z); dd=np.einsum('nii->ni',r); q=q*(dd/abs(dd))[:,None,:]; U=q/np.linalg.det(q)[:,None,None]**(1/3)
w3=np.exp(2j*np.pi/3); bad=0
for t in range(4):
    J=(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))*.35; H=J.conj().T@J; X=np.trace(H).real; Y=(X*X-np.trace(H@H).real)/2; Z=np.linalg.det(H).real; D=2*np.linalg.det(J).real
    ser=sum(float(co(j,k,l,m))*X**j*Y**k*Z**l*D**m for j in range(14) for k in range(7) for l in range(4) for m in range(8)); tr=np.einsum('nij,ij->n',U,J.conj())
    mc=np.mean([np.exp(2*(tr*w3**k).real) for k in range(3)],0); e=mc.std()/len(mc)**.5; print("    random J: series %.5f Haar %.5f +- %.5f"%(ser,mc.mean(),e)); bad+=abs(ser-mc.mean())>4*e
    V=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); V/=np.linalg.norm(V); lhs=abs(np.mean([np.exp(2*(tr*w3**k).real)*np.einsum('nij,ji->n',U*w3**k,V) for k in range(3)])); x=np.sqrt(X/3); n3=sum(rep[n].get((1,0),0)*x**n/f(n) for n in range(25))/3
    bad+=lhs>np.sqrt(3)*n3; print("    |int W tr UV| %.4f <= %.4f"%(lhs,np.sqrt(3)*n3))
# (3) monotonicity in beta: x^2-(2/3)x^3<=1 on [0,1] is clear; (4) baryon inequality at beta=0: 2/3(e1+e2) >= 3 s3
print("RESULT ingredients","PASS" if not bad else "FAIL")
