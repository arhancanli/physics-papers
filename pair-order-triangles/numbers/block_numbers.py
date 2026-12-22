"""Floating-point numbers of Sections 3, 10 and 11 of the paper, in the gauge (2.1).  They are not used in the proofs.
usage: python block_numbers.py       (about two minutes, about 1 GB)
Own code: matrices on the full 1024-dimensional Fock space of the block, restricted to sectors of given N and 2S_z."""
import numpy as np
np.set_printoptions(legacy='1.25')
def fock(m):
    D=1<<m; out=[]
    for j in range(m):
        A=np.zeros((D,D))
        for s in range(D):
            if s>>j&1: A[s^(1<<j),s]=(-1)**bin(s&((1<<j)-1)).count('1')
        out.append(A)
    return out
c=fock(10); q=lambda x,s:2*x+s; n=[a.T@a for a in c]; I=np.eye(1024); Ndiag=np.array([bin(s).count('1') for s in range(1024)]); Szd=np.array([sum((1 if j%2==0 else -1) for j in range(10) if s>>j&1) for s in range(1024)])
def hop(d,T=None):
    T=np.zeros((5,5)) if T is None else T
    for i,v in ((1,1),(3,1),(2,-1),(4,-1)): T[0,i]=T[i,0]=v
    T[1,3]=T[3,1]=d; T[2,4]=T[4,2]=-d; return T
K0=lambda d:-sum(hop(d)[x,y]*(c[q(x,s)].T@c[q(y,s)]) for x in range(5) for y in range(5) for s in (0,1) if hop(d)[x,y])
Ka,Kb=K0(0.),K0(1.)-K0(0.); Uop=sum((n[q(x,0)]-I/2)@(n[q(x,1)]-I/2) for x in range(5))
def sectors(d,U,vec=False):
    h=Ka+d*Kb+U*Uop; r={}
    for N in range(11):
        for m in (0,1,2,3,4,5):
            ix=np.where((Ndiag==N)&(Szd==m))[0]
            if len(ix): r[N,m]=(np.linalg.eigh(h[np.ix_(ix,ix)]) if vec else np.linalg.eigvalsh(h[np.ix_(ix,ix)]),ix)
    return r
def gap(d,U):
    r=sectors(d,U); E0=r[4,0][0][0]; return min([r[k][0][0]-E0 for k in r if k not in((4,0),(6,0))]+[r[4,0][0][1]-E0,r[6,0][0][1]-E0])
d,U,x=73/200,6/5,1/2; r=sectors(d,U,True); E0=r[4,0][0][0][0]
print('E0=%.9f  E(6)-E(4)=%.1e  gap=%.7f'%(E0,r[6,0][0][0][0]-E0,gap(d,U)))
print('lowest E(N)-E0, N=0..10:',[round(min(r[k][0][0][0] for k in r if k[0]==N)-E0,5) for N in range(11)])
print('2E(5)-E(4)-E(6)=%.6f'%(2*(min(r[k][0][0][0] for k in r if k[0]==5)-E0)))
print('levels in N=4: ',[(round(e-E0,5),k[1]) for k in ((4,0),(4,2),(4,4)) for e in r[k][0][0][:3]])
print('levels in N=5: ',[(round(e-E0,5),k[1]) for k in ((5,1),(5,3),(5,5)) for e in r[k][0][0][:3]])
def vecf(N): (e,V),ix=r[N,0]; f=np.zeros(1024); f[ix]=V[:,0]; return f
fm,fp=vecf(4),vecf(6)
D=sum(c[q(y,1)]@c[q(z,0)] for y,z in ((1,3),(3,1),(2,4),(4,2)))
if fm@D@fp<0: fm=-fm
print('c_Phi=%.6f'%(2*(fm@D@fp)))
A=np.array([[fm@c[q(y,1)]@c[q(z,0)]@fp for z in range(5)] for y in range(5)]); print('pair amplitudes <f-|c_{y dn}c_{z up}|f+>:\n',np.round(A,4)); print('symmetric in y,z:',abs(A-A.T).max(),' sum of squares',round((A**2).sum(),5),'eigenvalues',np.round(np.linalg.eigvalsh(A),4))
print('average density:',[round(float((fm@(n[q(y,0)]+n[q(y,1)])@fm+fp@(n[q(y,0)]+n[q(y,1)])@fp)/2),4) for y in range(5)])
print('density f-:',[round(float(fm@(n[q(y,0)]+n[q(y,1)])@fm),4) for y in range(5)],' f+:',[round(float(fp@(n[q(y,0)]+n[q(y,1)])@fp),4) for y in range(5)])
def couplings(d,U,x):                    # J_0, Delta and the sum of int m zeta, through the spectrum of the block
    r=sectors(d,U,True); E0=r[4,0][0][0][0]
    def gv(N): (e,V),ix=r[N,0]; f=np.zeros(1024); f[ix]=V[:,0]; return f
    fm,fp=gv(4),gv(6); w=[1,x,x,x,x]; a=[sum(w[y]*c[q(y,s)] for y in range(5)) for s in (0,1)]; ev,V=np.linalg.eigh(Ka+d*Kb+U*Uop-E0*I)
    L=[(s,t) for t in (1,0) for s in (0,1)]; op=lambda i:a[i[0]].T if i[1] else a[i[0]]
    amp=lambda i,j,bra,ket:(V.T@(op(i).T@bra))*(V.T@(op(j)@ket))                      # coefficients of <bra|i e^{-sk} j|ket>
    def ov(u,v): k=np.abs(u)+np.abs(v)>1e-13; e=ev[k]; return u[k]@(1/(e[:,None]+e[None,:]))@v[k]      # time integral of the product
    J0=JZ=nu=0
    for i in L:
        for j in L:
            if i[1]==j[1]: A1=amp(i,j,fp,fm) if i[1] else amp(i,j,fm,fp); J0+=ov(A1,A1)
            else: p,m_=amp(i,j,fp,fp),amp(i,j,fm,fm); z=(p-m_)/2; mm=(p+m_)/2; JZ+=ov(z,z); nu+=ov(mm,z)
    return J0,4*JZ/J0,nu
J0,Del,nu=couplings(d,U,x)
print('J0=%.8f Delta=%.10f  sum int m zeta=%.1e'%(J0,Del,nu))
from math import log,sqrt
def F(t,I3,K3,De=Del): r_=(.25-t*log(2)/3)/(2+De); return r_-.5*sqrt((1+De)*r_)*I3-t*K3/6 if r_>0 else -1
def root(I3,K3):
    lo,hi=0,.3
    for _ in range(80): mid=(lo+hi)/2; lo,hi=(mid,hi) if F(mid,I3,K3)>0 else (lo,mid)
    return lo
for nme,I3,K3 in (('bounds by hand:',.3991,.6614),('values:',.34988,.63065)): print(nme,'F(0)=%.6f tau_0=%.5f tau_0*J_0=%.4f c_Phi^2 F(0)/20=%.6f'%(F(0,I3,K3),root(I3,K3),root(I3,K3)*J0,(2*(fm@D@fp))**2*F(0,I3,K3)/20))
def edge(f,lo,hi):
    for _ in range(40): m=(lo+hi)/2; lo,hi=(m,hi) if f(m)>0 else (lo,m)
    return lo
print('window U at d=73/200: (%.4f, %.4f)'%(edge(lambda z:gap(d,z),1.2,1.0),edge(lambda z:gap(d,z),1.2,1.4)),' window d at U=6/5: (%.4f, %.4f)'%(edge(lambda z:gap(z,U),.365,.33),edge(lambda z:gap(z,U),.365,.42)))
print('gap along U at d=73/200:',[(u,round(gap(d,u),5)) for u in (1.10,1.12,1.14,1.16,1.18,1.20,1.21,1.22,1.24)])
print('spin of the lowest level N=5, 2S:',[(u,min((round(sectors(d,u)[5,m][0][0],9),-m) for m in (1,3,5))[1]*-1) for u in (1.0,1.1,1.14,1.20,1.215,1.24,1.3)])
O=np.zeros((5,5)); O[0,0]=1
for i in range(4): O[1+(i+1)%4,1+i]=1
print('O T O^T=-T:',np.array_equal(O@hop(d)@O.T,-hop(d)),' O w=w:',np.array_equal(O@np.array([1,x,x,x,x]),np.array([1,x,x,x,x])))
# ---------------------------------------------------------------- integrals I and K of (3.4), midpoint rule, extrapolated
def IK(m):
    q=(np.arange(m)+.5)*np.pi/m; C=np.cos(q); g=(C[:,None,None]+C[None,:,None]+C[None,None,:])/3; p=np.maximum(g,0)
    return np.array([(p*np.sqrt((1+g)/(1-g))).mean(),(p/(1-g)).mean()])
a1,a2=IK(100),IK(200); print('I=%.4f K=%.4f'%tuple(2*a2-a1))
# ---------------------------------------------------------------- weight omega_1=0
print('centre only, omega_1=0: Delta=%.4f at (73/200,6/5), %.4f at (3/8,5/4)'%(couplings(73/200,6/5,0.)[1],couplings(3/8,5/4,0.)[1]))
# ---------------------------------------------------------------- fine tuning: one amplitude changed
def lowest(T,U):
    h=-sum(T[x,y]*(c[q(x,s)].T@c[q(y,s)]) for x in range(5) for y in range(5) for s in (0,1) if T[x,y])+U*Uop; out={}
    for N in (3,4,5,6,7): ix=np.where((Ndiag==N)&(Szd==N%2))[0]; out[N]=np.linalg.eigvalsh(h[np.ix_(ix,ix)])[0]
    return out
for (x_,y_) in ((1,3),(0,1)):
    for dd in (.001,-.001):
        T=hop(d); T[x_,y_]+=dd; T[y_,x_]+=dd; e=lowest(T,U); s=e[6]-e[4]
        print('T_%d%d changed by %+.3f: E(6)-E(4)=%.3e, E(5) above both by %.5f, lambda^2 J_0 < |splitting| for lambda < %.5f'%(x_,y_,dd,s,e[5]-max(e[4],e[6]),(abs(s)/J0)**.5))
# ---------------------------------------------------------------- largest gap on the family
ts=np.arange(.26,.4601,.02); us=np.arange(.80,1.5501,.05); grid={(round(t,3),round(u,3)):gap(t,u) for t in ts for u in us}
b=max((v,k) for k,v in grid.items()); print('coarse grid: binding at t\' in',sorted({k[0] for k,v in grid.items() if v>0}),' largest gap %.5f at'%b[0],b[1])
best=(0,)
for t in np.arange(.356,.3841,.002):
    lo,hi=1.1,1.35
    for _ in range(26):
        u1,u2=lo+(hi-lo)*.382,lo+(hi-lo)*.618
        if gap(t,u1)<gap(t,u2): lo=u1
        else: hi=u2
    best=max(best,(gap(t,(lo+hi)/2),t,(lo+hi)/2))
print('largest gap found: Gamma=%.6f at t\'=%.3f U=%.4f'%best)
print('END')
