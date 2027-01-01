# Independent of gadgets.py. (1) Order four by Bloch's recursion on the full space of mediators and spectators, integers (common factors kept); counterterm included.
# (2) Tetrahedron with two real spins in rational arithmetic (integers over a common denominator), projections as polynomials in K. (3) chirality gadget, integers.
import numpy as np, itertools, resource
from fractions import Fraction as Fr
res=[]
def ck(n,ok,want=True): res.append(bool(ok)==want); print(('ok  ' if res[-1] else 'BAD ')+n+('' if want else ' (control, must fail)'),flush=True)
# (1) spectators: bits 0,1 qubits; 2,3,4,5 spins. strings: Z0 X1 P23 | X0 P34 | Z1 P45 (chain of overlapping swaps). letters act as signed permutations
ns=6; S=2**ns; st=np.arange(S)
def sw(i,j):
    d=((st>>i)^(st>>j))&1; return (st^(d<<i)^(d<<j),np.ones(S,int))
def X(i): return (st^(1<<i),np.ones(S,int))
def Z(i): return (st.copy(),1-2*((st>>i)&1))
one=(st.copy(),np.ones(S,int))
def ap(l,A): t,s=l; B=np.zeros_like(A); B[t]=(A.T*s).T; return B          # letter times matrix
def run(strings,g,kap,cnt=True,drop=None,two=None):
    med=[]
    for t,(s,gg,k) in enumerate(zip(strings,g,kap)):
        for e in itertools.product((1,-1),repeat=3):
            if e[0]*e[1]*e[2]==k: med.append([(gg*ei,l) for ei,l in zip(e+(1,),s)])
    if drop is not None: med.pop(drop)
    M=len(med); I=np.eye(S,dtype=np.int64)
    def L(a,A): return sum(c*ap(l,A) for c,l in med[a])
    # Omega_n as dict {set of flipped mediators: matrix}, H_n = P V Omega_(n-1), K Omega_n = -Q V Omega_(n-1) + sum_j Omega_j H_(n-j).
    # K = number of flips; only 1 and 2 are needed up to order four, so binary floating point is exact here (small integers over powers of two).
    Om={0:{frozenset():I.astype(float)}}; H={}
    for n in range(1,5):
        VO={}
        for f,A in Om[n-1].items():
            for a in range(M):
                h=f^{a}
                if len(h)+n>4 and h: continue                                 # cannot return to zero flips by order four
                VO[h]=VO.get(h,0)+L(a,A)
        H[n]=VO.get(frozenset(),0.*I)
        if n==4: break
        Om[n]={}
        for h in set(VO)|{h for j in range(1,n) for h in Om[j]}:
            if not h or len(h)+n>4: continue
            T=-VO.get(h,0.*I)
            for j in range(1,n):
                if h in Om[j]: T=T+Om[j][h]@H[n-j]
            Om[n][h]=T/len(h)
    return H
P12,P23,P34=sw(2,3),sw(3,4),sw(4,5)
strs=[[Z(0),X(1),P12,one],[X(0),P23,one,one],[Z(1),P34,one,one]]; g=[1,2,3]; kap=[1,-1,1]
H=run(strs,g,kap); I=np.eye(S,dtype=np.int64)
ck('orders 1 and 3 vanish, order 2 scalar',not H[1].any() and not H[3].any() and np.array_equal(H[2],H[2][0,0]*I))
def prod(ls):
    A=I
    for l in reversed(ls): A=ap(l,A)
    return A
m=lambda l: ap(l,I); P13,P24=sw(2,4),sw(3,5)
want=96*sum(k*gg**4*prod(s) for k,gg,s in zip(kap,g,strs))
ext=-8*(g[0]**2*g[1]**2*(m(P12)+m(P23)+m(P13))+g[1]**2*g[2]**2*(m(P23)+m(P34)+m(P24)))
d4=H[4]-1*(want+ext)
ck('order 4 = 96 sum k g^4 sigma - 8 g^2 g\'^2 (three swaps for each pair sharing ONE spin; none for the disjoint pair) + scalar',np.array_equal(d4,d4[0,0]*I))
d5=H[4]-1*want; ck('without the counterterm',np.array_equal(d5,d5[0,0]*I),False)
Hd=run(strs,g,kap,drop=1); ck('order 2 scalar with a mediator missing',np.array_equal(Hd[2],Hd[2][0,0]*I),False)
same=[[Z(0),P12,one,one],[X(0),P12,one,one]]; H=run(same,[1,1],[1,1]); d=H[4]-1*96*(prod(same[0])+prod(same[1])); ck('two strings with the SAME swap: no extra term',np.array_equal(d,d[0,0]*I))
# (2) rational: 4 S_i.S_j as integer matrices on spins 0..3 (tetrahedron), 4,5 real spins
n=6; D=64; s6=np.arange(D)
def dot4(i,j): d=((s6>>i)^(s6>>j))&1; A=np.zeros((D,D),dtype=object); A[:]=0; A[s6^(d<<i)^(d<<j),s6]=2; A[s6,s6]-=1; return A      # 2P-1 = 4 S.S
Id=np.zeros((D,D),dtype=object); Id[:]=0; Id[s6,s6]=1
K2=3*Id+sum(dot4(i,j) for i in range(4) for j in range(i))//2                # 2K = 3 + 2 sum S.S
PP=(2*Id-K2)@(6*Id-K2)                                                        # 12 P, since K in {0,1,3}
ck('12P is 12 times a projection of rank 2 x 4',np.array_equal(PP@PP,12*PP) and sum(PP[i,i] for i in range(D))==12*8)
e=[(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]; x=(1,2,4)                           # x_p rational; couplings J_k = sum x_p e_pk /2, plus a constant to be >= 0
J2=[sum(x[p]*e[p][k] for p in range(3)) for k in range(4)]; J2=[j-min(J2) for j in J2]
V8=sum(J2[k]*(dot4(k,4)+dot4(k,5)) for k in range(4))                         # V = V8/8
VP=V8@PP; ck('P V P = 0 and K V P = V P (also with the constant shift of the couplings)',not (PP@VP).any() and np.array_equal(K2@VP,2*VP))
lhs=-(VP.T@VP)                                                               # = -P V^2 P * 64*144
LL=lambda p:sum((e[p][k]*e[p][l]*(dot4(k,l) if k!=l else 3*Id)) for k in range(4) for l in range(4))   # 16 L_p.L_p
R=sum(x[p]**2*LL(p) for p in range(3)); rhs=-(2*dot4(4,5)+6*Id)@(PP@R@PP)    # -(1/3)(2 S.S + 3/2) sum x^2 L.L : = -(1/3)(2*dot4+6)/4 * R/16
ck('-P V K^-1 V P = -(1/3)(2 S5.S6 + 3/2) sum x_p^2 P L_p.L_p P, exactly',np.array_equal(3*lhs,rhs*1*1) )
bare=-(2*dot4(4,5))@(PP@R@PP); ck('without the one-body part',np.array_equal(3*lhs,bare),False)
ck('P L_p.L_q P = 0 for p != q',not any((PP@sum(e[p][k]*e[q][l]*(dot4(k,l) if k!=l else 3*Id) for k in range(4) for l in range(4))@PP).any() for p in range(3) for q in range(p)))
ck('sum_p L_p.L_p = 3 on singlets',np.array_equal(PP@sum(LL(p) for p in range(3))@PP,48*12*PP))
# (3) three spins: [P12,P23] and antisymmetriser, integers
a,b,c=dot4(0,1),dot4(1,2),dot4(0,2); p=lambda d:(d+Id)//2
ck('susu+usus = P12+P23+P13-1',np.array_equal(p(a)@p(b)@p(a)@p(b)+p(b)@p(a)@p(b)@p(a),p(a)+p(b)+p(c)-Id))
Xq=np.zeros((D,D),dtype=object);Xq[:]=0;Xq[s6^32,s6]=1;Zq=Id.copy();Zq[s6,s6]=1-2*((s6>>5)&1)
A,B=Xq@p(a),Zq@p(b); ck('(XP12 - ZP23)^2 = 2 - XZ [P12,P23]',np.array_equal((A-B)@(A-B),2*Id-Xq@Zq@(p(a)@p(b)-p(b)@p(a))) )
print('ALL OK' if all(res) else 'SOME BAD',len(res),'checks, peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
