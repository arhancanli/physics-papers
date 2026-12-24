# Certificate 1 for Lemma 4.5: a lower bound E* of half the bond energy, SU(3) at T<=1 and U(3) at T<=6/5.
# usage: energy_1.py su3 | u3 | control
# Basis with S+|a>=(3-a)|a+1>, S-|a>=a|a-1>: all matrix entries are >=0 and all terms of the exponential series are added,
# so rounding is a relative error below (number of nested additions)*2^-53 < 1e-9; the margin rel=1e-9 is applied in the safe direction.
import numpy as np, math, sys
G={'su3':(2,3,9/5,2/15),'u3':(0,18/5,3/2,1/12),'control':(2,3.3,9/5,2/15)}   # number of states without spin, 1/K, field h', K_0
name=sys.argv[1]; vac,invK,h,K0=G[name]; K=1/invK; d=4+vac; n=4
Sp=np.zeros((d,d)); Sm=np.zeros((d,d))
for a in range(3): Sp[a+1,a]=3-a; Sm[a,a+1]=a+1
def site(A,i):
    r=np.eye(1)
    for j in range(n): r=np.kron(r,A if j==i else np.eye(d))
    return r
P=[site(Sp,i) for i in range(n)]; Q=[site(Sm,i) for i in range(n)]
H=sum(P[i]@Q[(i+1)%n]+Q[i]@P[(i+1)%n] for i in range(n))/2          # H_4, the ring of four sites
M=sum(P[i]+Q[i] for i in range(n))/2                                # S1 summed over the ring
def series(X,kmax):                                                 # Tr e^X, Tr(M e^X), bound for the rest of the first series
    r=X.sum(axis=0).max(); T=np.eye(len(X)); z=float(len(X)); o=0.0  # column sums bound the spectral radius
    for k in range(1,kmax+1): T=T@X/k; z+=np.trace(T); o+=np.sum(M*T.T)
    return z,o,len(X)*math.exp((kmax+1)*math.log(r)-math.lgamma(kmax+2))/(1-r/(kmax+2))
rel=1e-9
z0,_,t0=series(3*K0*H,70); up=math.log((z0+t0)*(1+rel))/4
z,o,t=series(K*H+h*M,90); mu=o/z/4; dm=4*rel*mu+6*t/z/4             # the rest of the second series is at most 6 times the rest of the first
low=(math.log(z*(1-rel))-4*h*(mu+dm)+8*K*(mu-dm)**2)/4
E=(low-up)/(6*(K-K0)); T=1/(3*K)
W=1.5164; c=math.sqrt(1/6)+1e-12; J=W-.5-.5/(1+c); a=.5*(c/2+1/12)   # Lemma 4.4
watson=math.sqrt(6)/(32*math.pi**3)*math.prod(math.gamma(k/24) for k in (1,5,7,11))
F=lambda T:2*E*(1-a/(3*T))-T*J
print('Tr exp(3 K_0 H_4)',z0,'tail',t0,'upper bound of p',up); print('block: Z_4',z,'mu',mu,'tail',t,'lower bound of p',low)
print("Watson's integral",watson,'used',W,'| J <=',round(J+5e-6,5),'a <=',round(a+5e-6,5))
print('F(%.1f) ='%T,round(F(T),5),' F(0.1) =',round(F(.1),4),' second bound at T=0.1:',round(2*E-math.sqrt(2*E*a*J)-.1*J,4))
if name=='control': print('RESULT control T=1.1:','the bound is negative, as it must be' if F(T)<0 else 'WRONG'); sys.exit(int(F(T)>=0))
need={'su3':.35669,'u3':.42685}[name]; ok=E>=need and F(T)>0 and F(.1)>0
print('RESULT program 1',name,'E* = %.7f'%E,'>=',need,'PASS' if ok else 'FAIL'); sys.exit(int(not ok))
