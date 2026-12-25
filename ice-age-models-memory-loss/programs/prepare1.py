# Oscillator model, preparation for program 1. Reduction to z_j' = lam_j (H - z_j), D = sum m_j z_j + E(t), H = 1 where D < 0.
# Insolation from the table of eccentricity, obliquity, perihelion in ball arithmetic (python-flint); between the integer ages cubic pieces with central-difference slopes.
# Writes E, dE, ddE at both ends of every step 1/M kyr, the numbers lam, m, and bounds of the third and second derivative of E.
# Also prints the change of E when the central differences are replaced by the slopes of the natural cubic spline.
# usage: prepare1.py TABLE.gz OUT K0 M [par=val ...]
import sys, gzip, numpy as np
from flint import arb, ctx
from mpmath import mp, mpf, exp as mexp, quad
from scipy.linalg import solve_banded
ctx.prec=200; mp.dps=30
src,out,K0,M,NN=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),1000   # mean and standard deviation over the ages 0..NN
P=dict(x='1.3',y='0.5',z='0.8',al='0.15',be='0.5',ga='0.5',de='0.4',a='0.3',b='0.7',c='0.01',d='0.27',tV='15',tA='12',tC='5')
for q in sys.argv[5:]: k,v=q.split('='); P[k]=v
Q={k:arb(v) for k,v in P.items()}
rows=[l.replace('D','E').split() for l in gzip.open(src,'rt').read().splitlines()[:max(K0+3,NN+1)]]
for k,r in enumerate(rows): assert abs(float(r[0])+k)<1e-9
def ins(r,phi,lam):   # daily insolation in units S0/pi at latitude phi, true solar longitude lam
    e,o,w=arb(r[1]),arb(r[2]),arb(r[3]); sd=o.sin()*lam.sin(); cd=(1-sd*sd).sqrt(); sp,cp=phi.sin(),phi.cos(); ch=-(sp*sd)/(cp*cd); H=ch.acos()
    return ((1+e*(lam-w-arb.pi()).cos())/(1-e*e))**2*(H*sp*sd+cp*cd*(1-ch*ch).sqrt())
def norm(W,name):
    mu=sum(W[:NN+1],arb(0))/(NN+1); sd=(sum(((x-mu)**2 for x in W[:NN+1]),arb(0))/(NN+1)).sqrt()
    print(name,'mean and standard deviation for S0 = 1365 W/m2: %.2f and %.2f W/m2'%(float(mu)*1365/np.pi,float(sd)*1365/np.pi)); return [(x-mu)/sd for x in W]
pi=arb.pi(); I1=norm([ins(r,pi*65/180,pi/2) for r in rows],'I'); I2=norm([ins(r,-pi*60/180,pi*330/180) for r in rows],'J')
assert max(float(x.rad()) for x in I1+I2)<1e-30
y1=np.array([float(x) for x in I1]); y2=np.array([float(x) for x in I2])
# linear part, X=(V,A,C): eigenvalues -lam, lam[1]=1/tA, the other two from the (V,C) block
tV,tA,tC=Q['tV'],Q['tA'],Q['tC']; tr=-(1/tV+1/tC); det=1/(tV*tC)-Q['x']*Q['be']/(tV*tC); s=(tr*tr-4*det).sqrt(); mu=[(tr+s)/2,(tr-s)/2]; lam=[-mu[0],1/tA,-mu[1]]
r=[-(1+m*tV)/Q['x'] for m in mu]                      # C-component of the eigenvector (1, r_i) of the (V,C) block
def dec(p,q): return ((q-r[1]*p)/(r[0]-r[1]),(r[0]*p-q)/(r[0]-r[1]))
k=[1/(1+m*tA) for m in mu]                            # A follows the mode i with the factor k_i
def modes(fV,fC): w=dec(fV,fC); return [w[0],-(k[0]*w[0]+k[1]*w[1]),w[1]]   # constant forcing (fV,0,fC) in the three modes
gH=modes(arb(0),Q['ga']/tC); gI=modes(-Q['y']/tV,Q['al']/tC); g0=modes(Q['z']/tV,Q['de']/tC)
a,b=Q['a'],Q['b']; n=[a-b*k[0],-b,a-b*k[1]]; m=[n[j]*gH[j]/lam[j] for j in range(3)]
print('lam',[x.str(8) for x in lam],'m',[x.str(8) for x in m],'sum m*lam',float(sum((m[j]*lam[j] for j in range(3)),arb(0)).abs_upper()))
VH=[gH[0]/lam[0],gH[2]/lam[2]]; print('V = V^ + %.6f z1 + %.6f z3'%(float(VH[0]),float(VH[1])))
lf=np.array([float(x) for x in lam]); nf=np.array([float(x) for x in n]); qI=np.array([float(x) for x in gI]); q0=np.array([float(x) for x in g0])
def natural(y):   # derivatives with respect to the age of the natural cubic spline through all rows
    n=len(y); r=np.zeros(n); r[1:-1]=3*(y[2:]-y[:-2]); r[0]=3*(y[1]-y[0]); r[-1]=3*(y[-1]-y[-2]); ab=np.ones((3,n)); ab[1]=4.; ab[1,0]=ab[1,-1]=2.; return solve_banded((1,1),ab,r)
def spl(y,mode):  # cubic pieces, time runs forward: from age q+1 to age q; the missing value at age -1 is the quadratic extrapolation
    yy=lambda j: y[j] if j>=0 else 3*y[0]-3*y[1]+y[2]; sl=-natural(y) if mode=='natural' else np.array([(yy(j-1)-yy(j+1))/2 for j in range(K0+1)]); C=np.zeros((K0,4))
    for i in range(K0): q=K0-1-i; p0,p1,d0,d1=y[q+1],y[q],sl[q+1],sl[q]; C[i]=[p0,d0,3*(p1-p0)-2*d0-d1,2*(p0-p1)+d0+d1]
    return C
h=1./M; Js=np.arange(M)/M; N=K0*M
def sub(C):       # coefficients in the local variable s in [0,h]
    j=Js[None,:]; c0,c1,c2,c3=[C[:,i:i+1] for i in range(4)]; return np.stack([c0+j*(c1+j*(c2+j*c3)),c1+j*(2*c2+3*j*c3),c2+3*j*c3,c3+0*j],-1).reshape(-1,4)
eh=np.array([float((-x*h).exp()) for x in lam]); MU=np.array([[float(quad(lambda s:mexp(-mpf(lf[j])*(h-s))*s**p,[0,h])) for p in range(4)] for j in range(3)])
def table(mode):
    S1,S2=sub(spl(y1,mode)),sub(spl(y2,mode)); U=np.zeros((N+1,3)); ph=S1@MU.T*qI+MU[:,0]*q0; u=np.zeros(3)
    for i in range(N): u=u*eh+ph[i]; U[i+1]=u
    def der(U,s): # E and three derivatives at the local time s
        f=S1[:,0]+s*(S1[:,1]+s*(S1[:,2]+s*S1[:,3])); f1=S1[:,1]+s*(2*S1[:,2]+3*s*S1[:,3]); f2=2*S1[:,2]+6*s*S1[:,3]
        e=S2[:,0]+s*(S2[:,1]+s*(S2[:,2]+s*S2[:,3])); e1=S2[:,1]+s*(2*S2[:,2]+3*s*S2[:,3]); e2=2*S2[:,2]+6*s*S2[:,3]
        F=np.outer(f,qI)+q0; d1=-lf*U+F; d2=-lf*d1+np.outer(f1,qI); d3=-lf*d2+np.outer(f2,qI); c,d=float(Q['c']),float(Q['d'])
        return U@nf+d-c*e, d1@nf-c*e1, d2@nf-c*e2, d3@nf-c*6*S2[:,3]
    L=der(U[:-1],0.); R=der(U[1:],h); assert abs(L[0][1:]-R[0][:-1]).max()<1e-12 and abs(L[1][1:]-R[1][:-1]).max()<1e-12
    return np.stack([L[0],R[0],L[1],R[1],L[2],R[2]],1),abs(L[3]).max()*1.05+abs(R[3]).max()*.05,U
A,K3,U=table('central'); K2=abs(A[:,4:]).max()*1.02; A.tofile(out+'.bin'); np.array(list(lf)+[float(x) for x in m]+[K3,K2]+[float(x) for x in VH]).tofile(out+'.par'); np.save(out+'_Vhat.npy',U[:,0]+U[:,2])
print('steps',N,'bounds of the third and second derivative of E: %.4f %.4f'%(K3,K2),'range of E %.4f %.4f'%(A[:,0].min(),A[:,0].max()))
B,K3b,_=table('natural'); d=abs(A-B)[1000*M:]; k3=K3+K3b; print('RESULT natural cubic spline instead of central differences, ages %d to 0: |change of E| <= %.3g, |change of the slope of E| <= %.3g'%(K0-1000,d[:,:2].max()+h*h/8*(d[:,4:].max()+h*k3),d[:,2:4].max()+h*h/8*k3))
# floating-point orbit as a check
z=np.array([.5,.5,.5]); mf=np.array([float(x) for x in m]); on=[]; H0=0
for i in range(N):
    H=1. if mf@z+A[i,0]<0 else 0.
    if H>H0 and i*h>K0-1010: on.append(round(K0-i*h,1))
    H0=H; z=H+(z-H)*eh
print('floating-point onsets',on)
