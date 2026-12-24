# Test 2 of Sections 2 and 3 (written separately): exact rational arithmetic in the Grassmann algebra itself, torus 4 x 2 (8 sites, 16 generators).
from fractions import Fraction as Fr
from itertools import product
Ls=(4,2); V=8; X=[(a,b) for a in range(4) for b in range(2)]; I={x:i for i,x in enumerate(X)}; ep=[(-1)**(a+b) for a,b in X]
def nb(i,mu,s):   # neighbour and boundary sign
    x=list(X[i]); x[mu]+=s; w=1
    if x[mu]==Ls[mu]: x[mu]=0; w=-1
    if x[mu]<0: x[mu]=Ls[mu]-1; w=-1
    return I[tuple(x)],w
eta=lambda i,mu:1 if mu==0 else (-1)**X[i][0]
chi=lambda i:1<<(2*i); bar=lambda i:1<<(2*i+1); FULL=(1<<16)-1
def mul(m1,m2):   # sign and mask of the product of two ordered monomials
    if m1&m2: return 0,0
    s=0; t=m1>>1
    while t: s+=bin(t&m2).count('1'); t>>=1
    return (-1)**s,m1|m2
def mono(gens):
    s,m=1,0
    for g in gens:
        a,m=mul(m,g); s*=a
        if a==0: return 0,0
    return s,m
def times(E,c,mk):  # E*(1+c*monomial), monomial even
    R=dict(E)
    for k,v in E.items():
        s,m=mul(k,mk)
        if s: R[m]=R.get(m,0)+s*c*v
    return R
def weight(G,m):
    E={0:Fr(1)}
    for i in range(V):
        s,k=mono([chi(i),bar(i)]); E=times(E,m*s,k)
        for mu in (0,1):
            j,w=nb(i,mu,1); h=Fr(eta(i,mu)*w,2)
            s,k=mono([bar(i),chi(j)]); E=times(E,-h*s,k)
            s,k=mono([bar(j),chi(i)]); E=times(E,h*s,k)
            s,k=mono([chi(i),bar(i),chi(j),bar(j)]); E=times(E,G*s,k)
    return E
class St:
    def __init__(s,G,m): s.E=weight(G,m); s.Z=s.E[FULL]
    def ev(s,gens):
        a,k=mono(gens)
        if a==0: return Fr(0)
        b,_=mul(k,FULL^k); return a*b*s.E.get(FULL^k,Fr(0))/s.Z
Mx=lambda i:[chi(i),bar(i)]
cosv={0:1,1:0,2:-1,3:0}
n=bad=0
def ck(ok):
    global n,bad
    n+=1; bad+=(not ok)
for G in (Fr(1,10),Fr(39,10)):
    for m in (Fr(0),Fr(1,5)):
        st=St(G,m); ck(st.Z>0)
        S=[[st.ev([chi(i),bar(j)]) for j in range(V)] for i in range(V)]
        C=[[st.ev(Mx(i)+Mx(j)) for j in range(V)] for i in range(V)]; M=st.ev(Mx(0))
        ck(all(st.ev(Mx(i))==M for i in range(V)))
        # walks
        D=[[Fr(0)]*V for _ in range(V)]
        for i in range(V):
            for mu in (0,1):
                for s in (1,-1):
                    j,w=nb(i,mu,s); D[i][j]+=Fr(s*eta(i,mu)*w,2)
        def walks(x,y):
            tot=Fr(0); st_=[(x,(x,),Fr(1))]
            while st_:
                v,p,wt=st_.pop()
                if v==y: tot+=wt*st.ev([g for q in p for g in Mx(q)]); continue
                for u in range(V):
                    if D[v][u]!=0 and u not in p: st_.append((u,p+(u,),-wt*D[v][u]))
            return tot
        for y in range(V): ck(walks(0,y)==S[0][y])
        # infrared bounds, both channels, exact (cosines are 0,1,-1)
        for k in product(range(4),range(2)):
            E=(1-cosv[k[0]])+(1-(-1)**k[1])
            if E==0: continue
            re=lambda i,j: cosv[((X[i][0]-X[j][0])*k[0])%4]*(-1)**((X[i][1]-X[j][1])*k[1])
            lo=sum(re(i,j)*C[i][j] for i in range(V) for j in range(V))/V; tr=-sum(ep[i]*ep[j]*re(i,j)*C[i][j] for i in range(V) for j in range(V))/V
            ck(lo<=1/(2*G*E)); ck(tr<=1/(2*G*E))
        # symmetry lemma: S commutes with the signed shifts and reflections
        P1=[[Fr(0)]*V for _ in range(V)]; P2=[[Fr(0)]*V for _ in range(V)]; R1=[[Fr(0)]*V for _ in range(V)]
        for i in range(V):
            j,w=nb(i,0,1); P1[i][j]=Fr(w*(-1)**X[i][1]); j,w=nb(i,1,1); P2[i][j]=Fr(w)
            a,b=X[i]; j=I[((-a)%4,b)]; R1[i][j]=Fr((-1)**a*(1 if a==0 else -1))
        mm=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(V)) for j in range(V)] for i in range(V)]
        for U in (P1,P2,R1): ck(mm(U,D)==mm(D,U)); ck(mm(U,S)==mm(S,U) if m==0 or U is not R1 else True)
        if m==0: ck(all(S[i][j]==0 for i in range(V) for j in range(V) if ep[i]==ep[j]))
        # current identity  <O_x;pi_0>_T = -2 delta <M_0>
        def J(i,mu):
            j,w=nb(i,mu,1); h=Fr(eta(i,mu)*w,2)*ep[i]
            return [(-h,[bar(i),chi(j)]),(h,[bar(j),chi(i)]),(2*G*ep[i],Mx(i)+Mx(j))]
        for x in range(V):
            O=[(2*m*ep[x],Mx(x))]
            for mu in (0,1):
                O+=J(x,mu); j,_=nb(x,mu,-1); O+=[(-c,g) for c,g in J(j,mu)]
            e1=sum(c*st.ev(g) for c,g in O); e2=sum(c*st.ev(g+Mx(0)) for c,g in O)*ep[0]; e3=ep[0]*M
            ck(e1==2*ep[x]); ck(e2-e1*e3==(-2*M if x==0 else 0))
        # sum rule with loops
        print('G',G,'m',m,'S(0,1)=%.6f S(0,2)=%.6f <M>=%.6f <MM>nn=%.6f'%tuple(map(float,(S[0][I[(1,0)]],S[0][I[(2,0)]],M,C[0][I[(1,0)]]))))
print('RESULT torus 2','PASS' if bad==0 else 'FAIL','checks',n,'bad',bad)
