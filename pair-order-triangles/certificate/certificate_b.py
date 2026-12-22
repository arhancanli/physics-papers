"""Certificate, program B, for one block of five sites (Section 10.2 of the paper).  It shares no code with program A.
usage: python certificate_b.py t' U omega_1 [t13=<value>] [same]       (arguments and gauge as in program A)

Basis: determinants of the ten spin orbitals, orbital number 2*site+spin; sectors of given N only; integer matrices A_N = q*(k+E0) with a common denominator q.
 (H1)  characteristic polynomials over the integers.  All roots are real, so Descartes' rule of signs counts the roots above a rational number exactly.
       The spectra for N and 10-N are compared as polynomials.
 (H2)  J_0 and Delta are not computed from formula (3.3).  Two identical blocks are joined by one bond -sum_s(a*_{1s}a_{2s}+h.c.), a=sum_x w_x c_x, and the 4x4 matrix
       h_b = -P T_b k_b^{-1} T_b P of second-order energies is computed by conjugate gradients, with residuals in exact integers.
       J_0 is the coefficient of S1S1+S2S2 (absolute value), Delta*J_0 that of S3S3; the terms linear in S3 ("field terms") must vanish.
 (H3)  c_Phi = 2<f_-|D f_+>.
Output names: g = Gamma, J_3 = Delta*J_0, J_perp = coefficient of S1S1+S2S2, F(0) = the function (3.5) with I=0.3991.
Floating point is used only to guess vectors, shifts and approximate solutions, and to convert the final error bounds to decimals."""
import sys, itertools, math, numpy as np; from fractions import Fraction as Fr; from flint import fmpz_mat, fmpz_poly, fmpq_poly, fmpq, fmpz
d,U,x=[Fr(s) for s in sys.argv[1:4]]; opt=sys.argv[4:]
def refuse(s): print('REFUSED:',s); print('RESULT B REFUSED'); sys.exit(1)
edges=[(0,1,Fr(1)),(0,2,Fr(1)),(0,3,Fr(1)),(0,4,Fr(1)),(1,3,d),(2,4,d if 'same' in opt else -d)]
for o in opt:
    if o.startswith('t13='): edges[4]=(1,3,Fr(o[4:]))
if U<=0: refuse('the model needs repulsion U>0')
w=[Fr(1),x,-x,x,-x]; qd=math.lcm(4,*(4*e[2].denominator for e in edges),4*U.denominator); qw=x.denominator
occ={N:sorted(sum(1<<i for i in c) for c in itertools.combinations(range(10),N)) for N in range(11)}; pos={N:{s:i for i,s in enumerate(v)} for N,v in occ.items()}
def par(s,q): return -1 if bin(s&((1<<q)-1)).count('1')&1 else 1
def matrix(N):
    n=len(occ[N]); A=[[0]*n for _ in range(n)]
    for j,s in enumerate(occ[N]):
        dbl=sum(1 for y in range(5) if s>>(2*y)&3==3); A[j][j]=int(qd*(U*(dbl-Fr(N,2)+Fr(5,4))))
        for y,z,t in edges:
            for a,b in ((y,z),(z,y)):
                for sp in (0,1):
                    p,q=2*a+sp,2*b+sp
                    if s>>q&1 and not s>>p&1: r=s&~(1<<q); A[pos[N][r|1<<p]][j]-=int(qd*t)*par(s,q)*par(r,p)
    return A
Z={N:matrix(N) for N in range(11)}; P={N:fmpz_mat(Z[N]).charpoly() for N in range(11)}
def above(N,r):                               # number of roots of P_N that are > r, exact (Descartes, real-rooted), r rational in units 1/qd
    p=fmpq_poly(P[N])(fmpq_poly([fmpq(r.numerator,r.denominator),1])); c=[t for t in p.coeffs() if t!=0]; return sum(1 for u,v in zip(c,c[1:]) if (u>0)!=(v>0))
ev={N:np.linalg.eigvalsh(np.array(Z[N],float)/qd) for N in Z}; e4=ev[4][0]; lv=sorted((float(e-e4),N) for N in ev for i,e in enumerate(ev[N][:4]) if not (i==0 and N in(4,6)))
eqp=[P[N]==(P[10-N]) for N in range(5)]; print('B: charpoly(N)=charpoly(10-N) exactly for N=0..4:',eqp,'; next levels (E-E0,N):',[(round(e,7),N) for e,N in lv[:5]],' E(6)-E(4)=%.2e'%(ev[6][0]-e4))
if not all(eqp): refuse('E(4)=E(6) fails: the exchange of the triangles is no symmetry')
g=Fr(math.floor((lv[0][0]-2e-9)*2**44),2**44); lo,hi=[Fr(math.floor((e4+s)*2**44),2**44) for s in (-1e-9,1e-9)]
if g<=0: refuse('(H1): level with N=%d at %.6f'%(lv[0][1],lv[0][0]))
for N in range(11):
    n=len(occ[N]); c=(n-above(N,lo*qd),n-above(N,(hi+g)*qd)); 
    if c!=((0,1) if N in(4,6) else (0,0)): refuse('(H1) N=%d counts %s'%(N,c))
print('B: (H1) CERTIFIED exactly: E0 in [%.10f,%.10f], kernel N=4,6 (one state each), all other %d states of the block at least g=%.8f higher'%(lo,hi,1022,g))
SC=2**220                                      # fixed point integers
def toint(v): return fmpz_mat([[int(Fr(float(t))*SC)] for t in v])
def ground(N):                                 # iterative refinement with exact integer residuals
    A=np.array(Z[N],float)/qd; ev_,V=np.linalg.eigh(A); v=V[:,0]*np.sign(V[np.argmax(abs(V[:,0])),0]); n=len(v); Ai=fmpz_mat(Z[N]); X=[int(Fr(float(t))*SC) for t in v]
    Bd=np.block([[A-ev_[0]*np.eye(n),-v[:,None]],[v[None,:],np.zeros((1,1))]]); iB=np.linalg.inv(Bd)
    for it in range(16):
        x2=sum(t*t for t in X); Ax=[int(t) for t in (Ai*fmpz_mat([[t] for t in X])).entries()]; th=Fr(sum(a*b for a,b in zip(X,Ax)),x2*qd)       # Rayleigh quotient
        R=[Fr(a,qd)-th*b for a,b in zip(Ax,X)]; m=max(abs(t) for t in R); 
        if m<2**60: break
        s=float(m); z=iB@np.r_[[-float(t/m) for t in R],0]; X=[a+int(Fr(float(t))*m) for a,t in zip(X,z[:n])]
    r=math.sqrt(float(sum(t*t for t in R)/x2)); nn=math.sqrt(1.0*float(Fr(x2,SC*SC))); return X,th,1.5*r/float(g),nn
f4,t4,d4,n4=ground(4); f6,t6,d6,n6=ground(6); assert abs(t4-t6)<Fr(1,10**40); print('B: ground vectors: errors <= %.1e, %.1e; E0=%.15f'%(d4,d6,float(t4)))
norm=lambda X:(lambda s:[t*SC//s for t in X])(math.isqrt(sum(t*t for t in X))); f4,f6=norm(f4),norm(f6)      # unit up to 2^-200
def act(X,N,cf,dag,sp):                        # sum_y cf_y c_{y,sp} or c+ ; integer coefficients qw*w
    N2=N+(1 if dag else -1); R=[0]*len(occ[N2])
    for j,s in enumerate(occ[N]):
        for y in range(5):
            q=2*y+sp
            if cf[y] and bool(s>>q&1)!=bool(dag): R[pos[N2][s^(1<<q)]]+=cf[y]*par(s,q)*X[j]
    return R,N2
cw=[int(qw*t) for t in w]; F={-1:(f4,4),1:(f6,6)}
def Tb(u,v):                                   # -sum_s(a+_{1s}a_{2s}+a+_{2s}a_{1s})|f_u>|f_v>, operators of block 2 pass the N1 electrons of block 1.  a+_1a_2: (-1)^{N1}; a+_2a_1 : (-1)^{N1-1}
    (X,N1),(Y,N2)=F[u],F[v]; out={}
    for sp in (0,1):
        for up in (1,0):
            L,k1=act(X,N1,cw,up,sp); R,k2=act(Y,N2,cw,1-up,sp); s=-(-1)**N1 if up else -(-1)**(N1-1); m=(fmpz_mat([[s*t] for t in L]),fmpz_mat([R])); out.setdefault((k1,k2),[]).append(m)
    return out                                 # matrices / (SC^2 qw^2)
st={p:Tb(*p) for p in ((1,1),(1,-1),(-1,1),(-1,-1))}
def dense(l): 
    M_=l[0][0]*l[0][1]
    for a,b in l[1:]: M_+=a*b
    return M_
fl=lambda M_,sc:np.array([[float(Fr(int(M_[i,j]),sc)) for j in range(M_.ncols())] for i in range(M_.nrows())])
XS=2**90
def solve(R,k):                                # (k1+k2)Y=R by CG, twice (refinement), exact residual
    K1,K2=[np.array(Z[n],float)/qd-float(t4)*np.eye(len(occ[n])) for n in k]; A1,A2=[fmpz_mat(Z[n]) for n in k]; n1,n2=R.nrows(),R.ncols(); Y=fmpz_mat(n1,n2); sc=SC*SC*qw*qw; num,den=t4.numerator,t4.denominator; Rs=R
    for rnd in range(3):
        rf=fl(Rs,sc) if rnd==0 else fl(Rs,XS*2**130); X=np.zeros((n1,n2)); r=rf.copy(); p=r.copy(); rr=(r*r).sum(); r0=rr; it=0
        dg=np.diag(K1)[:,None]+np.diag(K2)[None,:]
        while rr>1e-26*r0 and it<4000: q_=K1@p+p@K2; al=rr/(p*q_).sum(); X+=al*p; r-=al*q_; r2=(r*r).sum(); p=r+(r2/rr)*p; rr=r2; it+=1
        Y+=fmpz_mat([[int(Fr(float(t))*XS*2**40) for t in row] for row in X])           # Y in units 1/(XS 2^40)
        yu=XS*2**40; H=(A1*Y+Y*A2)                                                      # /(qd*yu)
        e2=int(2*t4*2**200)                                                             # 2E0 in 2^-200 (error 2^-200)
        # residual in units 1/(XS*2^130): R/(sc) - H/(qd yu) + 2E0 Y/yu
        u_=XS*2**130; Rs=fmpz_mat([[int(R[i,j])*u_//sc-int(H[i,j])*u_//(qd*yu)+int(Y[i,j])*e2*u_//(yu<<200) for j in range(n2)] for i in range(n1)])
    res=math.sqrt(float(Fr(sum(int(t)**2 for t in Rs.entries()),u_*u_)))+1e-30; return Y,yu,res
SOL={}
def h(p,q):                                    # <p|h_b|q> with error bound
    val=Fr(0); err=0.
    for k in st[p]:
        if k in st[q]:
            if (q,k) not in SOL: SOL[q,k]=solve(dense(st[q][k]),k)
            Y,yu,res=SOL[q,k]; L=dense(st[p][k]); sc=SC*SC*qw*qw; v=sum(int(a)*int(b) for a,b in zip(L.entries(),Y.entries())); val-=Fr(v,sc*yu); nl=math.sqrt(float(Fr(sum(int(a)**2 for a in L.entries()),sc*sc))); err+=nl*res/(2*float(g))+1e4*(d4+d6)*(1+nl)**2/float(g)**2
    return val,err
D4=[h(p,p) for p in ((1,1),(1,-1),(-1,1),(-1,-1))]; off,eo=h((1,-1),(-1,1)); Jp=2*off; J3=D4[0][0]+D4[3][0]-D4[1][0]-D4[2][0]; e3=sum(t[1] for t in D4); fld=abs(D4[0][0]-D4[3][0])+abs(D4[1][0]-D4[2][0])
print('B: h_b on |s1 s2>: ++ %.12f  +- %.12f  -+ %.12f  -- %.12f ; pair hopping <+-|h_b|-+>=%.12f (errors <= %.0e); field terms <= %.1e'%(*[float(t[0]) for t in D4],float(off),e3+eo,float(fld)+e3))
J0=abs(Jp)
if not J0>2*eo: refuse('(H2) no pair hopping')
De=J3/J0; eD=(e3+float(De)*2*eo)/(float(J0)-2*eo)
D=0
for y,z in ((1,3),(3,1),(2,4),(4,2)):
    t,n_=act(f6,6,[int(i==z) for i in range(5)],0,0); t,n_=act(t,n_,[int(i==y) for i in range(5)],0,1); D+=sum(a*b for a,b in zip(f4,t))
cP=2*abs(Fr(D,SC*SC)); Dl=float(De); r0=1/(4*(2+Dl)); F3=r0-.5*math.sqrt((1+Dl)*r0)*.3991
print('B: J0=%.11f +- %.0e  J_3=%.11f  Delta=%.13f +- %.0e  sign of J_perp: %s  c_Phi=%.10f  F(0)=%.9f'%(float(J0),2*eo,float(J3),Dl,eD,'-' if Jp<0 else '+',float(cP),F3))
print('RESULT B OK' if De+Fr(eD)<1 and F3>1e-6 and float(fld)<=2*e3+1e-12 else 'RESULT B REFUSED: Delta<1 NOT satisfied')
