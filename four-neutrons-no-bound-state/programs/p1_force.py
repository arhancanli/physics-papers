# Program 1. The force: Argonne v18, neutron-neutron part; all constants copied from the article arXiv nucl-th/9408016 (tables I and II, equations of section II)
# units: fm; potentials returned as V/(hbar^2/M_n) in fm^-2. Second use as a program: scattering length, effective range, phase shifts vs. table "nn phase shifts"
import numpy as np
from math import sqrt
HC=197.32705; MPI0=134.9739; MPIC=139.5675; MN=939.56563; ALPHA=1/137.03599; MUN=-1.91304
HM=HC*HC/MN                       # MeV fm^2
C=2.1; R0=.5; A=.2; F2=.075; B=4.27
MU0=MPI0/HC; MU=(MPI0+2*MPIC)/3/HC
PAR={ # (S,type):(I,P,Q,R)
 (0,'c'):(-11.27028,3342.7664,1857.4367,0.),(0,'l2'):(.12472,16.7780,9.0972,0.),
 (1,'c'):(-7.62701,1811.5710,967.2603,1847.8059),(1,'l2'):(.06709,342.0669,185.4713,-615.2339),
 (1,'t'):(1.07985,0.,-190.0949,-811.2040),(1,'ls'):(-.62697,-570.5571,-309.3605,819.1222),(1,'ls2'):(.74129,9.3418,5.0652,-376.4384)}
def Y(mu,r): x=mu*r; return np.exp(-x)/x*(-np.expm1(-C*r*r))
def T(mu,r): x=mu*r; return (1+3/x+3/x**2)*np.exp(-x)/x*np.expm1(-C*r*r)**2
def W(r): return 1/(1+np.exp((r-R0)/A))
def rad(S,t,r):
    I,P,Q,R=PAR[S,t]; x=MU*r; return I*T(MU,r)**2+(P+x*Q+x*x*R)*W(r)
def opev(r): k=F2*(MPI0/MPIC)**2*MPI0/3; return k*Y(MU0,r),k*T(MU0,r)
def em(r): # coefficient of sigma.sigma and of S12 in the magnetic moment term
    x=B*r; k=-ALPHA*HC*(HC/MN)**2/4*MUN**2
    Fd=B**3*(1/16+x/16+x*x/48)*np.exp(-x); Ft=1-(1+x+x*x/2+x**3/6+x**4/24+x**5/144)*np.exp(-x)
    return k*2/3*Fd,k*Ft/r**3
def ops(S,L,Lp,J): # sigma.sigma, S12, L^2, L.S, (L.S)^2 between L and L'
    if S==0: return -3.,0.,float(L*(L+1)),0.,0.
    if L!=Lp: return 0.,6*sqrt(J*(J+1))/(2*J+1),0.,0.,0.
    s12=2. if L==J else (-2*(J-1)/(2*J+1) if L==J-1 else -2*(J+2)/(2*J+1)); ls=(J*(J+1)-L*(L+1)-2)/2
    return 1.,s12,float(L*(L+1)),ls,ls*ls
def V(S,L,Lp,J,r,emon=False):
    ss,s12,l2,ls,ls2=ops(S,L,Lp,J); y,t=opev(r); v=y*ss+t*s12
    if L==Lp: v=v+rad(S,'c',r)+l2*rad(S,'l2',r)
    if S==1:
        v=v+s12*rad(1,'t',r)
        if L==Lp: v=v+ls*rad(1,'ls',r)+ls2*rad(1,'ls2',r)
    if emon: a,b=em(r); v=v+a*ss+b*s12
    return v/HM
CH={'1S0':(0,0,[0]),'1D2':(0,2,[2]),'3P0':(1,0,[1]),'3P1':(1,1,[1]),'3P2':(1,2,[1,3]),'3F3':(1,3,[3]),'1G4':(0,4,[4]),'3F4':(1,4,[3,5])}
def pot(name,i,j,r,emon=False): S,J,ls=CH[name]; return V(S,ls[i],ls[j],J,r,emon)
# --- scattering by Numerov
def jn(l,x):
    s,c=np.sin(x),np.cos(x); a,b=s/x,s/x**2-c/x; f,g=-c/x,-c/x**2-s/x
    for n in range(l): a,b=b,(2*n+3)/x*b-a; f,g=g,(2*n+3)/x*g-f
    return a,f
def solve(name,E,R=20.,n=8000,emon=False):
    ls=CH[name][2]; m=len(ls); r=np.linspace(0,R,n+1)[1:]; h=r[0]; w=np.zeros((n,m,m)); I=np.eye(m)
    for i in range(m):
        for j in range(m): w[:,i,j]=pot(name,i,j,r,emon)
        w[:,i,i]+=ls[i]*(ls[i]+1)/r**2-E
    s0=min(ls); k0=0 if s0==0 else int(.05/h)  # start
    U0=np.diag([(r[k0]/r[k0+1])**(l+1) for l in ls]); U1=I.copy(); T_=I-h*h/12*w
    for k in range(k0+1,n-1):
        U2=np.linalg.solve(T_[k+1],(2*I+10*h*h/12*w[k])@U1-T_[k-1]@U0); U0,U1=U1,U2
        if k%200==0: s=np.linalg.inv(U1); U0=U0@s; U1=I.copy()
    return r[-2],r[-1],U0,U1
def Kmat(name,E,R=20.,n=8000,emon=False):
    k=sqrt(E); r1,r2,a,b=solve(name,E,R,n,emon); ls=CH[name][2]; m=len(ls)
    J=lambda r:np.diag([k*r*jn(l,k*r)[0] for l in ls]); N=lambda r:np.diag([k*r*jn(l,k*r)[1] for l in ls])
    X=np.linalg.solve(np.block([[J(r1),-N(r1)],[J(r2),-N(r2)]]),np.vstack([a,b])); return X[m:]@np.linalg.inv(X[:m])
if __name__=="__main__":
    print('hbar^2/M_n %.5f'%HM,'V(1S0) at .05,.5,1,1.5,2 fm MeV',np.round(pot('1S0',0,0,np.array([.05,.5,1,1.5,2.]))*HM,3))
    for i in ((0,'c'),(0,'l2'),(1,'c'),(1,'l2'),(1,'ls'),(1,'ls2')): # regularity at 0: d/dr of full central / other terms
        f=lambda r:rad(i[0],i[1],np.array([r]))[0]+(opev(np.array([r]))[0][0]*(-3 if i[0]==0 else 1) if i[1]=='c' else 0); print(i,'dv/dr(0)=%.2f'%((f(2e-3)-f(1e-3))/1e-3),end='; ')
    print()
    for emon,tab in ((False,(-18.818,2.834)),(True,(-18.487,2.840))):
        r1,r2,a,b=solve('1S0',1e-14,40.,16000,emon); asc=r2-b[0,0]/((b[0,0]-a[0,0])/(r2-r1)); E=2e-4; k=sqrt(E); kc=k/Kmat('1S0',E,40.,16000,emon)[0,0]
        print('EM',emon,'a=%.3f r=%.3f'%(asc,2*(kc+1/asc)/E),'published',tab)
    TAB={1:(57.07,0.00,.21,-.12,.02,0.,0.,0.),10:(57.48,.18,4.17,-2.24,.76,-.22,.01,-.04),50:(38.47,1.79,11.89,-8.48,6.08,-1.80,.32,-.70),150:(14.38,5.87,4.46,-17.58,14.45,-3.,1.07,-1.98),350:(-11.53,10.24,-14.87,-32.08,16.96,-1.83,.25,-2.97)}
    dg=lambda x:np.degrees(x)
    for El,t in TAB.items():
        E=El/2/HM; o=[dg(np.arctan(Kmat(n,E,emon=(n=='1S0'))[0,0])) for n in ('1S0','1D2','3P0','3P1')]
        K=Kmat('3P2',E); S=(np.eye(2)+1j*K)@np.linalg.inv(np.eye(2)-1j*K); d1,d2=np.angle(S[0,0])/2,np.angle(S[1,1])/2; e=np.arcsin(np.clip((S[0,1]/(1j*np.exp(1j*(d1+d2)))).real,-1,1))/2
        o+=[dg(d1),dg(e),dg(d2),dg(np.arctan(Kmat('3F3',E)[0,0]))]; print('T_lab',El,'own',np.round(o,2),'published',t)
