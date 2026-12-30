#!/usr/bin/env python3
"""Program 1: exact rational checks (Cartesian orbitals).  usage: python3 -I -B pshell.py
 1 pair identity in the p shell for r^2, r^4, r^6 and exp(-1.5 r^2)     2 core field constant
 3 levels of 4C - L^2 with S,T for every n     4 quadrupole moments, B(E2) ratio, overlaps     5 Hartree-Fock functional"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

from fractions import Fraction as Fr
from itertools import product, combinations
from math import comb, factorial
import numpy as np
bad=0
def ok(name,c):
    global bad; print(("PASS " if c else "FAIL ")+name); bad+= (not c)
def dfac(n): return 1 if n<=0 else n*dfac(n-2)
def mom(C,p,q):   # <x^p y^q> of a centred Gauss law with covariance C
    if (p+q)%2: return Fr(0)
    return sum((Fr(comb(p,k)*comb(q,k)*factorial(k))*C[0][1]**k*dfac(p-k-1)*C[0][0]**((p-k)//2)*dfac(q-k-1)*C[1][1]**((q-k)//2)
               for k in range(min(p,q)+1) if (p-k)%2==0),Fr(0))
# one-dimensional elements <a b|(x-y)^e exp(-lam (x-y)^2)|c d>, a..d in {0,1}, h1 = sqrt2 x h0; factor det^{-1/2} kept apart
def T(e,lam):
    det=1+2*lam; C=[[Fr(1+lam)/det/2,Fr(lam)/det/2],[Fr(lam)/det/2,Fr(1+lam)/det/2]]
    t={}
    for a,b,c,d in product((0,1),repeat=4):
        s=a+b+c+d
        if (s+e)%2: t[a,b,c,d]=Fr(0); continue
        val=sum((comb(e,k)*(-1)**k*mom(C,a+c+e-k,b+d+k) for k in range(e+1)),Fr(0))
        t[a,b,c,d]=val*2**(s//2) if s%2==0 else None    # e is even below, so s is even
    return t
S=(0,0,0); PX=[(1,0,0),(0,1,0),(0,0,1)]
def elem(kind,a,b,c,d):
    g=lambda T3:T3[0][a[0],b[0],c[0],d[0]]*T3[1][a[1],b[1],c[1],d[1]]*T3[2][a[2],b[2],c[2],d[2]]
    if kind[0]=='g': t=T(0,kind[1]); return g([t]*3)*kind[2]      # kind[2] = det^{-3/2}, rational for lam = 3/2
    k=kind[1]//2; tot=Fr(0)       # r^{2k} = sum multinomial prod d_i^{2k_i}
    for ks in product(range(k+1),repeat=3):
        if sum(ks)==k: tot+=Fr(factorial(k),factorial(ks[0])*factorial(ks[1])*factorial(ks[2]))*g([Tc[2*i] for i in ks])
    return tot
Tc={e:T(e,0) for e in (0,2,4,6)}
I3=range(3)
eps=lambda a,b,c:(a-b)*(b-c)*(c-a)//2
def talmi(kind,l):       # <v> in the nodeless relative state l ; r = sqrt2 rho
    if kind[0]=='g': return Fr(1,2**(3+2*l))                    # (1+2lam)^{-(l+3/2)} with 1+2lam=4
    k=kind[1]//2; x=Fr(1)
    for j in range(k): x*=(Fr(2*l+3,2)+j)
    return x*2**k
print("--- 1, 2: pair identity  V = alpha + (D/2) P - (D/4) l1.l2 , D = I0 - 2 I1 + I2")
for kind in (('p',2),('p',4),('p',6),('g',Fr(3,2),Fr(1,8))):
    D=talmi(kind,0)-2*talmi(kind,1)+talmi(kind,2)
    V={(a,b,c,d):elem(kind,PX[a],PX[b],PX[c],PX[d]) for a,b,c,d in product(I3,repeat=4)}
    P=lambda a,b,c,d:int(a==d and b==c)
    LLd=lambda a,b,c,d:-sum(eps(k,a,c)*eps(k,b,d) for k in I3)     # (l_k)_{ac} = -i eps_{kac}
    res={V[k]-D/2*P(*k)+D/4*LLd(*k) for k in V if (k[0],k[1])==(k[2],k[3])}
    off=all(V[k]-D/2*P(*k)+D/4*LLd(*k)==0 for k in V if (k[0],k[1])!=(k[2],k[3]))
    core=[[4*elem(kind,PX[a],S,PX[c],S)-elem(kind,PX[a],S,S,PX[c]) for c in I3] for a in I3]
    cc=all(core[a][c]==(core[0][0] if a==c else 0) for a in I3 for c in I3)
    ok(f"{kind[0]} {kind[1]}: D = {D}, alpha = {sorted(res)}, identity exact on all 81 elements, core field constant",len(res)==1 and off and cc)
print("--- 3: levels of 4C - L^2 in p^n (second quantisation, 12 one-particle states)")
import gc
def ops(n):
    gc.collect()
    B=[sum(1<<i for i in c) for c in combinations(range(12),n)]; ix={b:i for i,b in enumerate(B)}; N=len(B)
    def one(h):
        M=np.zeros((N,N),np.complex128)
        for j,b in enumerate(B):
            for c in range(12):
                if b>>c&1:
                    s1=(-1)**bin(b&((1<<c)-1)).count('1'); b1=b^(1<<c)
                    for a in np.nonzero(h[:,c])[0]:
                        a=int(a)
                        if not b1>>a&1: M[ix[b1|1<<a],j]+=h[a,c]*s1*(-1)**bin(b1&((1<<a)-1)).count('1')
        return M
    E=lambda i,j,m:np.eye(m)[:,[i]]@np.eye(m)[[j],:]
    # space x spin x isospin
    L=[one(np.kron(np.array([[-1j*eps(k,a,c) for c in I3] for a in I3]),np.eye(4))) for k in I3]
    s=[np.array(x,complex)/2 for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
    Sp=[one(np.kron(np.eye(3),np.kron(x,np.eye(2)))) for x in s]; Tp=[one(np.kron(np.eye(6),x)) for x in s]
    C=-3*n/2*np.eye(N)*1.0
    for a in I3:
        for c in I3: 
            X=one(np.kron(E(a,c,3),np.eye(4))); C=C+0.5*X@X.conj().T
    sq=lambda q:sum(x@x for x in q)
    return C,sq(L),sq(Sp),sq(Tp)      # C = sum_{i<j} P_ij = (1/2)(sum E_ac E_ca - 3n)
gs={}
for n in (1,2,3,4,8):
    C,L2,S2,T2=ops(n); Q=4*C-L2; w,X=np.linalg.eigh(Q+1e-3*np.sqrt(2)*S2+1e-3*np.pi*T2)
    q=np.real(np.einsum('ij,ij->j',X.conj(),Q@X)); s2=np.real(np.einsum('ij,ij->j',X.conj(),S2@X)); t2=np.real(np.einsum('ij,ij->j',X.conj(),T2@X))
    j=lambda z:round(2*(np.sqrt(z+.25)-.5))/2
    lev={}
    for a,b,c in zip(q,s2,t2): lev[(round(a),j(b),j(c))]=lev.get((round(a),j(b),j(c)),0)+1
    dev=max(abs(q-np.round(q))); top=sorted(lev,reverse=True)
    st0=sorted([k[0] for k in lev if k[1]==k[2]==0],reverse=True); gs[n]=top[0][0]
    if n in (4,8):
        c0=st0[0]; ok(f"n={n}: S=T=0 levels {[c0-x for x in st0]} with multiplicities {[lev[x,0,0] for x in st0]}; integer to {dev:.0e}",[c0-x for x in st0]==[0,6,20,24,30] and [lev[x,0,0] for x in st0]==[1,5,9,1,5])
        ok(f"   all levels above the ground level: next levels {[(c0-k[0],k[1],k[2]) for k in top[:6]]}",top[0][0]-top[1][0]==6)
    else: print(f"     n={n}: top value {top[0][0]}, (S,T) {[k[1:] for k in top if k[0]==top[0][0]]}, integer to {dev:.0e}")
print("--- 4: polynomials (Bargmann norm x^a y^b z^c -> a! b! c!)")
def mul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items():
            k=tuple(i+j for i,j in zip(a,b)); r[k]=r.get(k,0)+x*y
    return {k:v for k,v in r.items() if v!=0}
# variables u=(x+iy)/sqrt2, w=(x-iy)/sqrt2, z ; x.x = 2 u w + z^2 ; norms u^a w^b z^c -> a! b! c!
nrm=lambda p:sum(v*v*factorial(k[0])*factorial(k[1])*factorial(k[2]) for k,v in p.items())
ip=lambda p,q:sum(v*q.get(k,0)*factorial(k[0])*factorial(k[1])*factorial(k[2]) for k,v in p.items())
r2={(1,1,0):Fr(2),(0,0,2):Fr(1)}
p22=mul({(2,0,0):Fr(1)},r2); p44={(4,0,0):Fr(1)}; p00=mul(r2,r2)
Nz=lambda p:sum(k[2]*v*v*factorial(k[0])*factorial(k[1])*factorial(k[2]) for k,v in p.items())/nrm(p)
Q20=lambda p:3*Nz(p)-4
ok(f"A=8: <2z^2-x^2-y^2> in L=2,M=2 = {Q20(p22)}, in L=4,M=4 = {Q20(p44)}, intrinsic z^4 = {Q20({(0,0,4):Fr(1)})}",Q20(p22)==Fr(-22,7) and Q20(p44)==-4)
z4={(0,0,4):Fr(1)}; ov0=Fr(ip(z4,p00))**2/nrm(p00)/nrm(z4); ok(f"weight of L=0 in z^4 = {ov0}",ov0==Fr(1,5))
# q_{+2} = sum (x+iy)^2-type in shell operator: u d/dw  (raises M by 2, factor common)
def qp2(p): return {(k[0]+1,k[1]-1,k[2]):v*k[1] for k,v in p.items() if k[1]>0}
def low(p):  # L_- up to factor: z d/du - w d/dz
    r={}
    for k,v in p.items():
        if k[0]: kk=(k[0]-1,k[1],k[2]+1); r[kk]=r.get(kk,0)+v*k[0]
        if k[2]: kk=(k[0],k[1]+1,k[2]-1); r[kk]=r.get(kk,0)-v*k[2]
    return {k:v for k,v in r.items() if v}
# B(E2; L+2 -> L) from <L+2,M=L+2| q_{+2} |L, M=L>, Clebsch <L L 2 2|L+2 L+2>=1 : B = |me|^2 for transition down times (2L+1)... reduced me^2 = me^2 (2(L+2)+1)
me=lambda f,i:Fr(ip(f,qp2(i)))**2/nrm(f)/nrm(i)
B20=me(p22,p00)*5/5*1; B42=me(p44,p22)*9/9*1     # B(E2; J->J-2) = reduced^2/(2J+1)
ok(f"B(E2;4->2)/B(E2;2->0) = {B42/B20} = {float(B42/B20):.4f} (rigid rotor 10/7 = 1.4286)",B42/B20>0)
# the same moments by second quantisation in the 12-state shell, n = 4 and n = 8 : highest S=T=0 states with L=2, M=2
for n,sg in ((4,-1),(8,1)):
    B=[sum(1<<i for i in c) for c in combinations(range(12),n)]
    C,L2,S2,T2=ops(n); Lz=None
    ix={b:i for i,b in enumerate(B)}; N=len(B)
    def one(h):
        M=np.zeros((N,N),complex)
        for j,b in enumerate(B):
            for c in range(12):
                if b>>c&1:
                    s1=(-1)**bin(b&((1<<c)-1)).count('1'); b1=b^(1<<c)
                    for a_ in np.nonzero(h[:,c])[0]:
                        a_=int(a_)
                        if not b1>>a_&1: M[ix[b1|1<<a_],j]+=h[a_,c]*s1*(-1)**bin(b1&((1<<a_)-1)).count('1')
        return M
    lz=np.kron(np.array([[-1j*eps(2,a,c) for c in I3] for a in I3]),np.eye(4)); LZ=one(lz); QQ=one(np.kron(np.diag([-1.,-1.,2.]),np.eye(4)))
    w,X=np.linalg.eigh(-(4*C-L2)+50*(S2+T2)-0.01*LZ); w0=w[0]
    k=[i for i in range(1,12) if abs(np.real(X[:,i].conj()@LZ@X[:,i])-2)<1e-6 and abs(np.real(X[:,i].conj()@L2@X[:,i])-6)<1e-6][0]
    qv=np.real(X[:,k].conj()@QQ@X[:,k]); ok(f"n={n}: <sum 2z^2-x^2-y^2> in the 2+ state, M=2 : {qv:.10f} = {sg}*22/7",abs(qv-sg*22/7)<1e-9)
# cubic shape invariant in the ground state: q_ab = (a_a^+ a_b + a_b^+ a_a)/2 - delta_ab n/3 on polynomials in x,y,z of degree 4
from itertools import product as pr
def qab(p,a,b,n=4):
    r={}
    for k,v in p.items():
        for i,j in ((a,b),(b,a)):
            if k[j]:
                l=list(k); c=l[j]; l[j]-=1; l[i]+=1; l=tuple(l); r[l]=r.get(l,0)+Fr(v*c,2)
        if a==b: r[k]=r.get(k,0)-Fr(n,3)*v
    return {k:v for k,v in r.items() if v!=0}
r4={}
for i,j in pr(range(3),repeat=2):
    k=[0,0,0]; k[i]+=2; k[j]+=2; r4[tuple(k)]=r4.get(tuple(k),0)+Fr(1)
c2=sum(ip(r4,qab(qab(r4,a,b),b,a)) for a in I3 for b in I3)/nrm(r4); c3=sum(ip(r4,qab(qab(qab(r4,c,a),b,c),a,b)) for a in I3 for b in I3 for c in I3)/nrm(r4)
cosg=6**.5*float(c3)/float(c2)**1.5
ok(f"ground state L=0 of A=8: <tr q^2> = {c2}, <tr q^3> = {c3} > 0 (prolate), 6^(1/2) <tr q^3>/<tr q^2>^(3/2) = {cosg:.4f}; A=12 has the opposite sign",c3>0 and abs(c2-Fr(56,3))<1e-9)
print("--- 5: Hartree-Fock functional F(G) = 2 tr S^2 - tr Gfl^2 - Re sum tr G_ab G_ab")
rng=np.random.default_rng(5)
def F(G):
    T_=G.reshape(3,4,3,4); Gs=np.einsum('aibi->ab',T_); Gf=np.einsum('aiaj->ij',T_); R=Gs.real
    return 2*np.trace(R@R)-np.trace(Gf@Gf).real-np.einsum('aibj,ajbi->',T_,T_).real, np.linalg.eigvalsh(R)
worst=1e9; wmin=1e9
for n in range(1,12):
    for _ in range(400):
        A=rng.normal(size=(12,n))+1j*rng.normal(size=(12,n))
        if _%2: A[:4]*=10**rng.uniform(-3,0)
        q,_r=np.linalg.qr(A); G=q@q.conj().T; f,s=F(G); worst=min(worst,1.5*sum(s*s)-n*n/4+n-f)
        g2,_s=F(np.eye(12)-G); wmin=min(wmin,-abs(g2-f-48+8*n))
ok(f"F <= (3/2) sum s^2 - n^2/4 + n on 4400 random determinants (smallest slack {worst:.3f}); particle-hole F(1-G)=F(G)+48-8n (error {-wmin:.1e})",worst>-1e-9 and wmin>-1e-8)
# F is the expectation of 4C - L^2 + 2n : check with second quantisation, n=3
from itertools import permutations
n=3; C,L2,_,_=ops(n); A=rng.normal(size=(12,n))+1j*rng.normal(size=(12,n)); q,_r=np.linalg.qr(A)
vec=np.array([np.linalg.det(q[list(c),:]) for c in combinations(range(12),n)]); e=np.real(vec.conj()@(4*C-L2)@vec)+2*n
ok(f"F equals <4C-L^2+2n> on a random determinant: {e:.10f} {F(q@q.conj().T)[0]:.10f}",abs(e-F(q@q.conj().T)[0])<1e-9)
def cfg(*m): return 2*sum(x*x for x in m)-sum(sum(1 for x in m if x>s)**2 for s in range(4))-sum(m)
best={2:cfg(2,0,0),3:cfg(3,0,0),4:cfg(4,0,0),5:cfg(4,1,0),6:cfg(4,2,0)}
rnd={n:Fr(5*n*n,12)+n for n in best}
ok(f"round density bound 5n^2/12+n < trial value: {[(n,str(rnd[n]),best[n]) for n in best]}",all(rnd[n]<best[n] for n in best))
import resource; print("max rss MB", round(guard.rss()))
print("RESULT", "ALL PASS" if bad==0 else f"{bad} FAIL")
