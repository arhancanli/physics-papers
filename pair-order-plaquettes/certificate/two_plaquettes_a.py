"""EXACT CERTIFICATE FOR THE BLOCK OF TWO PLAQUETTES (Table 1), PROGRAM A.   usage: python3 two_plaquettes_a.py U_num U_den tden [noflux|badgap6|badgap7|badgap8]
The last argument is a control, a wrong input that must be refused: flux 0, or in the sector N=6, 7, 8 a shift slightly above the next level.
Floating point only PROPOSES (approximate Cholesky factors, vectors, solutions of Sylvester equations).  Every accepted statement is checked in exact integer or
rational arithmetic: int64 with an explicit overflow bound, Python integers, or a BLAS product of integer matrices whose partial sums are all below 2^53 (Cauchy-Schwarz),
hence exact in doubles in any order of summation; each such product is also tested modulo a prime with random vectors (Freivalds).
Conventions: sites 0..7, squares 0123 and 4567, links 1-4 and 2-7 of strength t'=1/tden, H=-hopping+U sum n_up n_dn, k=H-mu N-c0, v0=U/2-mu.
(H1): H-s+8xx^T = LL^T+E with |E| bounded exactly, so lambda_2(H)>=s-|E| (sectors N=6,8, x ground vector) or lambda_1(H)>=s-|E| (other N; no xx^T).
Sectors: every multiplet with N electrons is seen at S^z=0 or 1/2; N>8 by particle-hole, spec(16-N)=spec(N)+U(8-N).
(H2), Delta: q=sum_xy int <L1_x|e^{-s k1}|R1_y><L2_x|e^{-s k2}|R2_y>ds = sum_x L1_x^T X L2_x, k1 X+X k2=sum_y R1_y R2_y^T; the residual of a rounded X is computed exactly,
|error| <= |sum_x L1_x L2_x^T|_F |residual|_F/(gamma1+gamma2); exchange of the true vectors f for the rounded ones costs at most 110 dv/(gamma1+gamma2) (norms of sum_x L1_x L2_x^T are <=5)."""
import sys, time, itertools, numpy as np, scipy.sparse as ss, scipy.sparse.linalg as sl, scipy.linalg as la
from fractions import Fraction as Fr
from math import isqrt
T0=time.time(); a1,a2,td=map(int,sys.argv[1:4]); mode=sys.argv[4] if len(sys.argv)>4 else ''; U=Fr(a1,a2); h=td.bit_length()-1; assert td==1<<h and h<=10 and (U*2**h).denominator==1; UI=int(U*2**h)
def refuse(s): print("A REFUSED:",s); print("RESULT A REFUSED"); sys.exit(1)
usq=lambda x: Fr(isqrt((x*2**160).__ceil__())+1,2**80)                       # upper bound of a square root
e=[1,-1,1,-1,1,-1,1,-1]; bonds=[(0,1,2**h),(1,2,2**h),(2,3,2**h),(3,0,2**h),(4,5,2**h),(5,6,2**h),(6,7,2**h),(7,4,2**h),(1,4,1),(2,7,1)]
assert all(e[x]*e[y]==-1 for x,y,_ in bonds); pop=lambda s:np.bitwise_count(s).astype(np.int64)
def states(nu,nd): return np.array(sorted(sum(1<<i for i in p)|sum(1<<(8+i) for i in q) for p in itertools.combinations(range(8),nu) for q in itertools.combinations(range(8),nd)),dtype=np.int64)
def ham(S):                                                                   # 2^h H, exact
    n=len(S); r=[np.arange(n)]; c=[np.arange(n)]; v=[UI*pop(S&(S>>8)&255)]
    for x,y,t in bonds:
        for o in (0,8):
            for p,q in ((x+o,y+o),(y+o,x+o)):
                j=np.nonzero((S>>q&1==1)&(S>>p&1==0))[0]; lo,hi=min(p,q),max(p,q); s=S[j]; r.append(np.searchsorted(S,s^(1<<p)^(1<<q))); c.append(j); v.append(-t*(1-2*(pop(s&(((1<<hi)-1)^((2<<lo)-1)))&1)))
    A=ss.csr_matrix((np.concatenate(v),(np.concatenate(r),np.concatenate(c))),shape=(n,n),dtype=np.int64); assert abs(A-A.T).nnz==0; return A
def op(S,f,q,cr,S2):                                                          # c_q (cr=0) or c*_q (cr=1) on the vector f over S, result over S2
    j=np.nonzero((S>>q&1)==(0 if cr else 1))[0]; g=np.zeros(len(S2),dtype=f.dtype); i=np.searchsorted(S2,S[j]^(1<<q)); assert (S2[i]==S[j]^(1<<q)).all(); g[i]=f[j]*(1-2*(pop(S[j]&((1<<q)-1))&1)); return g
def prod(A,B):                                                                # A B^T for integer-valued float matrices, exact
    ra=int((A.astype(np.int64)**2).sum(1).max()); rb=int((B.astype(np.int64)**2).sum(1).max()); assert max(abs(A).max(),abs(B).max())<2**27 and ra*rb<2**106
    G=A@B.T; P=33554393; rng=np.random.default_rng(7); z=rng.integers(0,P,(B.shape[0],2)); m=lambda M:M.astype(np.int64)%P
    assert ((m(G)@z-m(A)@((m(B).T@z)%P))%P==0).all(); return G                 # n*2^50<2^63
def cert(HI,s,x):                                                             # exact lower bound for the lowest eigenvalue of H-s(+8xx^T); s in units 2^-30, x integer vector in units 2^-24
    n=HI.shape[0]; A=HI.toarray()*2**(48-h); A[np.diag_indices(n)]-=s*2**18
    if x is not None: A+=8*np.outer(x,x)
    try: L=np.linalg.cholesky(A.astype(float)/2.**48)
    except np.linalg.LinAlgError: refuse("not positive definite, n=%d, shift %.6f"%(n,s/2**30))
    L1=np.rint(L*2.**24); L2=np.rint((L-L1/2.**24)*2.**44); del L
    A-=prod(L1,L1).astype(np.int64); M=prod(L1,L2).astype(np.int64); assert abs(A).max()<2**40; A=A*2**20-(M+M.T); A=(abs(A)>>6)+1; assert int(A.max())**2*n<2**63                # |entry|<=64 A
    F=2**12*sum(int(t) for t in (A*A).sum(1)); l2=sum(int(t) for t in (L2.astype(np.int64)**2).sum(1)); return usq(Fr(F))/2**68+Fr(l2,2**88)
SEC={}; low={}
for N in range(9):
    nu=N//2; S=states(nu,N-nu); HI=ham(S); SEC[N]=(S,HI)
    w=np.linalg.eigvalsh(HI.toarray()/2.**h)[:3] if len(S)<200 else None
    if w is None or N in (6,8):
        w,V=sl.eigsh(HI.astype(float)/2.**h,k=3,which='SA',tol=1e-15,ncv=60,v0=np.cos(np.arange(len(S))*1.7)+.3); o=np.argsort(w); w=w[o]; V=V[:,o]
        if N in (6,8): SEC[N]=(S,HI,V[:,0]/np.linalg.norm(V[:,0]))
    low[N]=w
muf=(low[8][0]-low[6][0])/2; cf=low[6][0]-6*muf; Uf=float(U)
lv=sorted([(x-muf*N-cf,N) for N in low for x in low[N]]+[(x+Uf*(8-N)-muf*(16-N)-cf,16-N) for N in range(8) for x in low[N]]); gapf=lv[2][0]
if {lv[0][1],lv[1][1]}!={6,8} or gapf<1e-6: refuse("(H1): lowest levels %s"%[(round(float(a),6),N) for a,N in lv[:3]])
print("A: U=%s t'=1/%d floating-point guide: mu=%.10f, next levels %s  [%.0fs]"%(U,td,muf,[(round(float(a),6),N) for a,N in lv[2:5]],time.time()-T0),flush=True)
lo={}
for N in range(9):
    S,HI=SEC[N][:2]; g=N in (6,8); s=int(np.floor((low[N][1 if g else 0]-0.005*gapf*(-3 if mode=='badgap%d'%N else 1))*2**30)); x=np.rint(SEC[N][2]*2.**24).astype(np.int64) if g else None
    er=cert(HI,s,x); lo[N]=Fr(s,2**30)-er; print("A: N=%d dim %d: %s eigenvalue >= %.9f (exact residual norm <= %.1e) [%.0fs]"%(N,len(S),"second" if g else "lowest",float(lo[N]),float(er),time.time()-T0),flush=True)
f44={}; f30={}; rho={}; dE={}; dv={}
for N in (6,8):
    S,HI,f=SEC[N]; F=np.rint(f*2.**44).astype(np.int64); assert int(abs(HI).sum(1).max())*int(abs(F).max())<2**63; Hf=(HI@F).astype(object); F=F.astype(object); nn=sum(int(t)**2 for t in F); r=Fr(int(sum(F*Hf)),nn*2**h); r=Fr(round(r*2**60),2**60); R=[Fr(int(b),2**h)-r*int(c) for b,c in zip(Hf,F)]
    r2=sum(t*t for t in R); d=usq(r2/nn); assert r+d<lo[N]; w=usq(r2/2**88)/(lo[N]-r); n2=Fr(nn,2**88); al=usq(n2-w*w)-Fr(1,2**79); G=np.rint(f*2.**30).astype(np.int64); dd=usq(sum((Fr(int(a),2**44)-Fr(int(b),2**30))**2 for a,b in zip(F,G)))
    rho[N]=r; dE[N]=d; dv[N]=abs(1-usq(n2))+Fr(1,2**78)+2*w+dd; f44[N]=F; f30[N]=G         # f~=alpha f+w', |w'|<=w, |f~|-w<=alpha<=|f~|
mu=(rho[8]-rho[6])/2; c0=rho[6]-6*mu; ds=20*(dE[6]+dE[8]); sg=lambda N:mu*N+c0; gam={}
for N in range(9):
    gam[N]=lo[N]-sg(N)-ds
    if N<8: gam[16-N]=(lo[N] if N!=6 else rho[6]-dE[6])+U*(8-N)-sg(16-N)-ds
Gam=min(gam.values()); DV=max(dv.values()); assert Gam>0
Sp=0
for N in (6,8):
    S=SEC[N][0]; S2=states(N//2+1,N//2-1); Si=states(N//2,N//2-1); t=sum(op(Si,op(S,f44[N],8+x,0,Si),x,1,S2) for x in range(8)); t=usq(Fr(sum(int(a)**2 for a in t),2**88)); assert t+5*dv[N]<Fr(7,5); Sp=max(Sp,t)
print("A: (H1) PROVED: v0=%.10f +- %.0e, k>=Gamma=%.9f on the complement of span(f_-,f_+) for all N=0..16 (worst N=%d); gamma_5,7,9 >= %.6f %.6f %.6f; |S+f|<=%.0e; |f-f~|<=%.1e"%(float(U/2-mu),float(ds),float(Gam)-5e-10,min(gam,key=gam.get),*[float(gam[N])-5e-7 for N in (5,7,9)],float(Sp),float(DV)),flush=True)
S6,S8=SEC[6][0],SEC[8][0]; D=0
for (i,j),sgn in zip(((0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)),(1,-1)*4):
    for p,q in ((i,j),(j,i)): m=states(3,4); D+=sgn*sum(int(a)*int(b) for a,b in zip(f44[6],op(m,op(S8,f44[8],p,0,m),8+q,0,S6)))
D=abs(Fr(D,2**88)); eD=16*3*DV; assert D>eD; print("A: c_Phi = %.8f +- %.0e"%(float(2*D),float(2*eD)),flush=True)
S7,H7=SEC[7]; S5,H5=SEC[5]; cols=lambda l:np.array(l).T; tau=np.array(e if mode=='noflux' else [1]*8,dtype=np.int64)
a=cols([op(S8,f30[8],x,0,S7) for x in range(8)]); b=cols([op(S6,f30[6],8+x,1,S7) for x in range(8)]); p=a*np.array(e); d=cols([op(S6,f30[6],x,0,S5) for x in range(8)])
wv={7:la.eigh(H7.toarray()/2.**h,overwrite_a=True,check_finite=False),5:la.eigh(H5.toarray()/2.**h,overwrite_a=True,check_finite=False)}; HH={7:H7,5:H5}; sh={7:(7,sg(7)),9:(7,sg(9)-U),5:(5,sg(5))}
print("A: spectra ready [%.0fs]"%(time.time()-T0),flush=True)
def quad(k1,L1,R1,k2,L2,R2):
    (m1,s1),(m2,s2)=sh[k1],sh[k2]; w1,V1=wv[m1]; w2,V2=wv[m2]; B=(R1*tau)@R2.T                      # units 2^-60, |entry|<=2^60 by Cauchy-Schwarz
    X=V1@(((V1.T@(R1*tau/2.**30))@((R2/2.**30).T@V2))/(w1[:,None]+w2[None,:]-float(s1+s2)))@V2.T; H1=HH[m1]*2**(16-h); H2=HH[m2]*2**(16-h)
    St=round((s1+s2)*2**36); aa,bb=St>>20,St&(2**20-1); eS=2*ds+Fr(1,2**37); rs=int(abs(H1).sum(1).max()+abs(H2).sum(1).max())+abs(aa)+2; mx=float(abs(X).max())*1.01+1e-9; px=min(44,62-int(np.ceil(np.log2(rs*mx)))); assert px>=30
    XI=np.rint(X*2.**px).astype(np.int64); del X; mi=int(abs(XI).max()); assert rs*mi<2**62 and 2**20*mi<2**63
    T=H1@XI; T+=(H2@XI.T).T; T-=aa*XI; T-=(bb*XI)>>20; T-=B>>(44-px); n1,n2=T.shape; T=(abs(T)>>8)+1; assert int(T.max())**2*n2<2**63                   # |entry|<=256 T
    res=(256*usq(Fr(sum(int(t) for t in (T*T).sum(1))))+2*usq(Fr(n1*n2)))/2**(16+px); assert int(abs(XI>>16).max())**2*n2<2**63; fx=sum(int(t) for t in ((XI>>16)**2).sum(1)); nx=(usq(Fr(fx))+usq(Fr(n1*n2)))*2**16/2**px; res+=eS*nx
    Xl=XI&(2**20-1); Xh=XI>>20; v=0; Lt=(L1*tau).T; assert int(abs(Lt).sum(1).max())*max(2**20,int(abs(Xh).max()))<2**63; Ph=Lt@Xh; Pl=Lt@Xl
    for x in range(8): v+=sum((int(i)*2**20+int(j))*int(k) for i,j,k in zip(Ph[x],Pl[x],L2[:,x]))
    gg=gam[k1]+gam[k2]; return Fr(v,2**(60+px)),(Fr(501,100)*res+110*DV)/gg
q=[]
for t in ((7,a,b,7,a,b),(9,p,p,9,p,p),(7,b,b,7,b,b),(9,p,p,7,b,b),(7,a,a,7,a,a),(5,d,d,5,d,d),(7,a,a,5,d,d)): q.append(quad(*t)); print("A: q%d = %.8f +- %.1e [%.0fs]"%(len(q)-1,float(q[-1][0]),float(q[-1][1]),time.time()-T0),flush=True)
J=4*q[0][0]; eJ=4*q[0][1]; Z=2*(q[1][0]+q[2][0]-2*q[3][0]+q[4][0]+q[5][0]-2*q[6][0]); eZ=2*(q[1][1]+q[2][1]+2*q[3][1]+q[4][1]+q[5][1]+2*q[6][1]); l=q[1][0]-q[2][0]+q[4][0]-q[5][0]; el=sum(q[i][1] for i in (1,2,4,5))
if J<=eJ: refuse("(H2): J0=%.6f is not proved positive"%float(J))
D0,D1=(Z-eZ)/(J+eJ),(Z+eZ)/(J-eJ); f8=lambda x,up:(int(x*10**8)+(1 if up else 0))/1e8
print("A: J0 = %.8f +- %.1e; %.8f < Delta < %.8f; nu0(d=3) = %.6f +- %.0e"%(float(J),float(eJ),f8(D0,0),f8(D1,1),float(3*l),float(3*el)))
if D1>=1: refuse("Delta<1 is not proved: upper end %.8f"%float(D1))
print("RESULT A OK  U=%s t'=1/%d Gamma>=%.6f Delta<=%.6f  [%.0fs]"%(U,td,int(Gam*10**6)/1e6,(int(D1*10**6)+1)/1e6,time.time()-T0))
