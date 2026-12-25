# Oscillator model, preparation for program 2, written separately: insolation with mpmath (50 digits), forced response of the ORIGINAL system (V,A,C) by Taylor steps, modes from numpy.
# usage: prepare2.py TABLE.gz OUT K0 M [par=val ...]
import sys, gzip, numpy as np
from mpmath import mp, mpf
mp.dps=50; src,out,K0,M=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); par=dict(x=1.3,y=.5,z=.8,al=.15,be=.5,ga=.5,de=.4,a=.3,b=.7,c=.01,d=.27,tV=15.,tA=12.,tC=5.)
for q in sys.argv[5:]: k,v=q.split('='); par[k]=float(v)
P=lambda k:par[k]
R=[l.replace('D','E').split() for l in gzip.open(src,'rt').read().splitlines()[:K0+3]]
def W(e,o,w,phi,lam):
    e,o,w=mpf(e),mpf(o),mpf(w); d=mp.asin(mp.sin(o)*mp.sin(lam)); H=mp.acos(-mp.tan(phi)*mp.tan(d)); rho=(1-e*e)/(1+e*mp.cos(lam-w-mp.pi)); return (H*mp.sin(phi)*mp.sin(d)+mp.cos(phi)*mp.cos(d)*mp.sin(H))/rho**2
def nm(v): u=v[:1001]; m=mp.fsum(u)/1001; s=mp.sqrt(mp.fsum((x-m)**2 for x in u)/1001); return [(x-m)/s for x in v]
A=nm([W(r[1],r[2],r[3],mp.radians(65),mp.pi/2) for r in R]); B=nm([W(r[1],r[2],r[3],mp.radians(-60),mp.radians(330)) for r in R])
A=np.array([float(x) for x in A]); B=np.array([float(x) for x in B])
def pieces(Y): # cubic on [age k+1, age k], as polynomial in s (kyr), Catmull-Rom
    ext=lambda j: Y[j] if j>=0 else 3*Y[0]-3*Y[1]+Y[2]; o=[]
    for k in range(K0-1,-1,-1):
        p=[ext(k+2),ext(k+1),ext(k),ext(k-1)]; o.append([p[1],(p[2]-p[0])/2,p[0]-2.5*p[1]+2*p[2]-.5*p[3],1.5*(p[1]-p[2])+.5*(p[3]-p[0])])
    return np.array(o)
def natural(Y): # the same pieces from the natural cubic spline through all rows
    from scipy.interpolate import CubicSpline
    n=len(Y); c=CubicSpline(np.arange(n)-(n-1.),Y[::-1],bc_type='natural').c; return np.array([c[::-1,n-2-k] for k in range(K0-1,-1,-1)])
h=1./M
Mx=np.array([[-1/P('tV'),0,-P('x')/P('tV')],[1/P('tA'),-1/P('tA'),0],[-P('be')/P('tC'),0,-1/P('tC')]]); f0=np.array([P('z')/P('tV'),0,P('de')/P('tC')]); fI=np.array([-P('y')/P('tV'),0,P('al')/P('tC')]); n=np.array([P('a'),-P('b'),0.])
from math import comb
def table(pa,pb):
    x=np.zeros(3); T=np.zeros((K0*M,6)); i=0; hp=h**np.arange(14)
    for k in range(K0):
        for j in range(M):
            s=j*h; c=[sum(comb(r,q)*pa[k][r]*s**(r-q) for r in range(q,4)) for q in range(4)]; e=[sum(comb(r,q)*pb[k][r]*s**(r-q) for r in range(q,4)) for q in range(4)]
            co=[x]   # Taylor coefficients of x: x_{q+1} = (Mx x_q + f_q)/(q+1)
            for q in range(13):
                f=(fI*c[q] if q<4 else 0)+(f0 if q==0 else 0); co.append((Mx@co[q]+f)/(q+1))
            pol=np.array([n@co[q] for q in range(14)]); pol[:4]-=P('c')*np.array(e); pol[0]+=P('d')
            T[i]=[pol[0],pol@hp,pol[1],sum(q*pol[q]*h**(q-1) for q in range(1,14)),2*pol[2],sum(q*(q-1)*pol[q]*h**(q-2) for q in range(2,14))]
            x=sum(co[q]*hp[q] for q in range(14)); i+=1
    return T
T=table(pieces(A),pieces(B)); T2=table(natural(A),natural(B)); dd=abs(T-T2)[1000*M:]; k3=(abs(T[:,5]-T[:,4]).max()+abs(T2[:,5]-T2[:,4]).max())/h*1.3
print('RESULT natural cubic spline instead of central differences, ages %d to 0: |change of E| <= %.3g, |change of the slope of E| <= %.3g'%(K0-1000,dd[:,:2].max()+h*h/8*(dd[:,4:].max()+h*k3),dd[:,2:4].max()+h*h/8*k3))
w,V=np.linalg.eig(Mx); o=np.argsort(-w); w,V=w[o].real,V[:,o].real; Vi=np.linalg.inv(V); g=Vi@np.array([0,0,P('ga')/P('tC')]); lam=-w; m=(n@V)*g/lam; VH=V[0]*g/lam
K3=abs(T[:,5]-T[:,4]).max()/h*1.3; K2=abs(T[:,4:]).max()*1.02
T.tofile(out+'.bin'); np.array(list(lam)+list(m)+[K3,K2]+list(VH)).tofile(out+'.par'); print('lam',lam,'m',m,'VH',VH,'K3 %.4f K2 %.4f'%(K3,K2))
