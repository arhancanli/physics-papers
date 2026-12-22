"""Certificate, program A, for one block of five sites (Section 10.2 of the paper).
usage: python certificate_a.py t' U omega_1 [t13=<value>] [same]       (all numbers are fractions, for example 73/200 6/5 1/2)
Controls: t13=<value> changes the amplitude of the bond 13 only; "same" gives both triangles the same sign.

Block: sites 0..4, repulsion U on every site.  Gauge: c_2, c_4 have the opposite sign to the paper, so all four bonds to the centre have amplitude 1,
the bond 13 has t', the bond 24 has -t', and the contact orbital has the weights w=(1,x,-x,x,-x), x=omega_1.
Basis: products of the states of the up and of the down electrons, sectors (Nup,Ndn).  Everything final is in ball arithmetic (300 bits).
 (H1)  number of eigenvalues below two rational shifts by LDL^T in balls, in the 21 sectors with Nup>=Ndn (a pivot containing 0 stops the program);
       ground vectors by inverse iteration in balls, error <= sqrt(2)*|residual|/Gamma.
 (H2)  J_0 and Delta: the time integrals are <p|X|q> with k1 X + X k2 = u v^T; X is found in floating point and refined, its residual is evaluated
       in balls, and the error is at most |p||q||residual|/(2 Gamma).
 (H3)  c_Phi = 2<f_-|D f_+>.
Output names: g = Gamma, "4 sum int zeta^2" = Delta*J_0, "field" = coefficient of the term linear in S^3 (must contain 0), F(0) = the function (3.5) with I=0.3991."""
import sys, itertools, numpy as np; from fractions import Fraction as Fr; from flint import arb, arb_mat, fmpq, ctx
ctx.prec=300; d,U,x=[Fr(s) for s in sys.argv[1:4]]; opt=dict(s.split('=') if '=' in s else (s,'1') for s in sys.argv[4:]); M=5
def refuse(s): print('REFUSED:',s); print('RESULT A REFUSED'); sys.exit(1)
B=lambda f:arb(fmpq(Fr(f).numerator,Fr(f).denominator))
T=[[Fr(0)]*5 for _ in range(5)]
def se(a,b,v): T[a][b]=T[b][a]=Fr(v)
for i in (1,2,3,4): se(0,i,1)
se(1,3,Fr(opt['t13']) if 't13' in opt else d); se(2,4,d if 'same' in opt else -d); w=[Fr(1),x,-x,x,-x]
O=[[Fr(0)]*5 for _ in range(5)]; O[0][0]=Fr(1)
for i in range(4): O[1+(i+1)%4][1+i]=Fr(-1)
mm=lambda P,Q:[[sum(P[i][k]*Q[k][j] for k in range(5)) for j in range(5)] for i in range(5)]; tr=lambda P:[list(r) for r in zip(*P)]
dual=mm(mm(O,T),tr(O))==[[-v for v in r] for r in T]; print('A: O T O^T = -T exactly: %s;  O w = w: %s'%(dual,[sum(O[i][j]*w[j] for j in range(5)) for i in range(5)]==w))
if U<=0: refuse('U>0 is required (repulsion)')
S=[[m for m in range(32) if bin(m).count('1')==n] for n in range(6)]; I=[{m:i for i,m in enumerate(s)} for s in S]; sg=lambda m,q:(-1)**bin(m&((1<<q)-1)).count('1')
def hop(n):
    A=[[Fr(0)]*len(S[n]) for _ in S[n]]
    for j,m in enumerate(S[n]):
        for q in range(5):
            if m>>q&1:
                for p in range(5):
                    if T[p][q] and not m>>p&1: r=m^(1<<q); A[I[n][r|1<<p]][j]-=T[p][q]*sg(m,q)*sg(r,p)
    return A
HO=[hop(n) for n in range(6)]
def ham(a,b):
    na,nb=len(S[a]),len(S[b]); H=[[Fr(0)]*(na*nb) for _ in range(na*nb)]
    for i in range(na):
        for j in range(nb):
            r=i*nb+j; H[r][r]+=U*(bin(S[a][i]&S[b][j]).count('1')-Fr(a+b,2)+Fr(5,4))
            for k in range(na):
                if HO[a][i][k]: H[r][k*nb+j]+=HO[a][i][k]
            for k in range(nb):
                if HO[b][j][k]: H[r][i*nb+k]+=HO[b][j][k]
    return H
def inertia(H,s):                      # number of eigenvalues < s, balls, fails if a pivot contains 0
    n=len(H); A=[[B(v) if v else arb(0) for v in r] for r in H]; s=B(s); neg=0
    for i in range(n): A[i][i]-=s
    for k in range(n):
        p=A[k][k]
        if not (p>0 or p<0): raise ArithmeticError('pivot')
        neg+=bool(p<0); nz=[j for j in range(k+1,n) if not A[k][j].is_zero()]
        for i in nz:
            f=A[k][i]/p
            for j in nz:
                if j>=i: A[i][j]-=f*A[k][j]; A[j][i]=A[i][j]
    return neg
HH={(a,b):ham(a,b) for a in range(6) for b in range(a+1)}; low={k:np.linalg.eigvalsh(np.array(H,float)) for k,H in HH.items()}
q=lambda z:Fr(int(np.floor(z*2**44)),2**44); E0=low[2,2][0]; lo,hi=q(E0-1e-9),q(E0+1e-9); lv=sorted([(e-E0,a+b,a-b) for (a,b),v in low.items() for e in v[:3] if not (a==b and a in(2,3) and e==v[0])]); g=q(lv[0][0]-2e-9)
print('A: lowest levels besides the two ground states (E-E0, N, 2Sz):',[(round(float(e),7),N,m) for e,N,m in lv[:4]],' E(6)-E(4)=%.1e'%(low[3,3][0]-E0))
if g<=0: refuse('(H1): a level with N=%d lies %.6f from the ground states'%(lv[0][1],lv[0][0]))
cnt={k:(inertia(H,lo),inertia(H,hi+g)) for k,H in HH.items()}; bad=[(k,c) for k,c in cnt.items() if c!=((0,1) if k in((2,2),(3,3)) else (0,0))]
if bad: refuse('(H1) counts (Nup,Ndn),(below E0,below E0+g): %s'%bad)
if not dual and not (abs(low[3,3][0]-E0)<1e-12): refuse('E(4) and E(6) are not degenerate: difference %.3e'%(low[3,3][0]-E0))
if not dual: refuse('the exchange of the triangles is no symmetry: degeneracy not exact')
print('A: (H1) CERTIFIED: E0 in [%.10f,%.10f]; one level each in (2,2),(3,3), none elsewhere below E0+g, g>=%.8f; all 21 sectors Nup>=Ndn'%(lo,hi,g))
AM=lambda R:arb_mat(R); toA=lambda H:arb_mat([[B(v) for v in r] for r in H]); nrm=lambda v:sum((v[i,j]**2 for i in range(v.nrows()) for j in range(v.ncols())),arb(0)).sqrt()
mid=lambda v:arb_mat([[v[i,j].mid() for j in range(v.ncols())] for i in range(v.nrows())]); g_=B(g)
def ground(k):
    H=toA(HH[k]); n=H.nrows(); w_,V=np.linalg.eigh(np.array(HH[k],float)); v=arb_mat([[arb(float(z))] for z in V[:,0]]); s=arb(float(w_[0]-1e-7)); K=H-arb_mat([[s if i==j else 0 for j in range(n)] for i in range(n)])
    for _ in range(9): v=mid(K.solve(v)); v=mid(v*(1/nrm(v)))
    e=(v.transpose()*H*v)[0,0]/(nrm(v)**2); r=nrm(H*v-v*e); er=arb(2).sqrt()*r/(g_-B(hi-lo)); return v,e.mid(),er
fm,em,dm=ground((2,2)); fp,ep,dp=ground((3,3)); assert abs(em-ep)<arb('1e-40') and dm<arb('1e-40') and dp<arb('1e-40'); print('A: ground vector errors <= %.1e, %.1e; E0=%s'%(float(dm.upper()),float(dp.upper()),em.str(25,radius=False)))
def opw(v,a,b,sp,dag,cf):              # sum_x cf_x c_{x,sp} (or c+) on v in (a,b)
    n=a if sp==0 else b; m=n+(1 if dag else -1); a2,b2=(m,b) if sp==0 else (a,m); nb,nb2=len(S[b]),len(S[b2]); R=[[arb(0)] for _ in range(len(S[a2])*nb2)]
    for i,ma in enumerate(S[a]):
        for j,mb in enumerate(S[b]):
            z=v[i*nb+j,0]; s=ma if sp==0 else mb
            for y in range(5):
                if cf[y] and bool(s>>y&1)!=bool(dag):
                    c=B(cf[y])*sg(s,y)*((-1)**a if sp else 1); t=I[m][s^(1<<y)]; k=(t*nb2+j) if sp==0 else (i*nb2+t); R[k][0]+=c*z
    return arb_mat(R),(a2,b2)
KK={}
def kk(s):
    s=(max(s),min(s)) if s not in HH else s
    if s not in KK: H=HH[s]; n=len(H); Kf=np.array(H,float)-float(em)*np.eye(n); KK[s]=(toA(H)-arb_mat([[em if i==j else 0 for j in range(n)] for i in range(n)]),np.linalg.eigh(Kf))
    return KK[s]
def J(p,q_,u,v,s1,s2,ga,gb):               # int <p|e^{-s k1}|u><q|e^{-s k2}|v> ds
    K1,(e1,V1)=kk(s1); K2,(e2,V2)=kk(s2); R=u*v.transpose(); X=arb_mat(R.nrows(),R.ncols()); D=e1[:,None]+e2[None,:]
    for _ in range(4):
        Rf=np.array([[float(R[i,j].mid()) for j in range(R.ncols())] for i in range(R.nrows())]); X=mid(X+arb_mat((V1@((V1.T@Rf@V2)/D)@V2.T).tolist())); R=u*v.transpose()-K1*X-X*K2
    return (p.transpose()*X*q_)[0,0]+arb(0,1)*(nrm(p)*nrm(q_)*nrm(R)/(ga+gb)).upper()
a,s5=opw(fp,3,3,1,0,w); b,s5b=opw(fm,2,2,0,1,w); assert s5==s5b==(3,2); c,s3=opw(fm,2,2,1,0,w); h,s7=opw(fp,3,3,0,1,w)      # a=c_dn f+, b=c+_up f-, c=c_dn f-, h=c+_up f+
wn=nrm(a)**2+nrm(b)**2+nrm(c)**2+nrm(h)**2; dv=(dm+dp)*200*(1+wn)**2/g_                                   # crude: effect of the vector errors (each <1e-40)
F2=2*J(a,a,b,b,s5,s5,g_,g_); Z1=J(a,a,a,a,s5,s5,g_,g_)-2*J(a,c,a,c,s5,s3,g_,g_)+J(c,c,c,c,s3,s3,g_,g_); Z2=J(b,b,b,b,s5,s5,g_,g_)-2*J(b,h,b,h,s5,s7,g_,g_)+J(h,h,h,h,s7,s7,g_,g_)
pad=arb(0,1)*dv.upper(); F2+=pad; Z=(Z1+Z2)/2+pad; J0=2*F2; De=4*Z/J0; l=J(h,h,h,h,s7,s7,g_,g_)-J(b,b,b,b,s5,s5,g_,g_)+J(a,a,a,a,s5,s5,g_,g_)-J(c,c,c,c,s3,s3,g_,g_)
if not F2>0: refuse('(H2) J0>0 not shown: %s'%F2.str(8))
D=arb(0)
for y,z in ((1,3),(3,1),(2,4),(4,2)):
    t,_=opw(fp,3,3,0,0,[Fr(int(i==z)) for i in range(5)]); t,_=opw(t,2,3,1,0,[Fr(int(i==y)) for i in range(5)]); D+=(fm.transpose()*t)[0,0]
cP=2*abs(D)+pad; r0=1/(4*(2+De)); F3=r0-((1+De)*r0).sqrt()*arb('0.3991')/2
print('A: J0=%s 4 sum int zeta^2=%s\nA: Delta=%s  field=%s  c_Phi=%s'%(J0.str(12),(4*Z).str(12),De.str(14),l.str(3),cP.str(10)))
print('A: F(0)=%s'%F3.str(8))
print('RESULT A OK' if De<1 and F3>0 and l.contains(0) else 'RESULT A REFUSED: Delta<1 NOT satisfied')
