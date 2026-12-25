# finite path L (atoms start to feel the charge at t=0): energy in the light waves of a frequency band after the path L, effective-medium leading order, given n.
# E(T) = (1/2) int d^3K/(2 pi)^3 S |v f_T|^2 |(e^{ixT}-1)/x|^2, x = w'-v K_z, w'=K/n, S = K^2 (n^2-1)^2/(4 pi n^4), f_T = 4 pi i Om sin(th)/(K^2-Om^2), Om = v K_z
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(70)
import numpy as np
from math import pi
def EL(n,v,w1,w2,L):
    T=L/v; w,ww=np.polynomial.legendre.leggauss(400); w=w1+(w+1)/2*(w2-w1); ww=ww*(w2-w1)/2; tot=0
    N=int(max(4000,40*w2*n*v*T)); mu=-1+(np.arange(N)+.5)*2/N
    for a,b in zip(w,ww):
        K=n*a; x=a-v*K*mu; ker=np.where(abs(x*T)<1e-6,T*T,(2*np.sin(x*T/2)/np.where(x==0,1,x))**2)
        S=K*K*(n*n-1)**2/(4*pi*n**4); f2=16*pi**2*(v*K*mu)**2*(1-mu**2)/(K*K*(1-v*v*mu*mu))**2
        tot+=b*n*K*K*2*pi/(8*pi**3)*.5*S*v*v*(f2*ker).sum()*2/N
    return tot
if __name__=='__main__':
    n=1.5; w1,w2=.0027,.0047
    for v in (.6,.65,.7,.9):
        W=max(0,1-1/(n*v)**2)*(w2*w2-w1*w1)/2; r=[]
        for L in (1e3,3e3,1e4,3e4): r.append((L,EL(n,v,w1,w2,L)))
        mu=(np.arange(200000)+.5)/1e5-1; C=2/pi*n*(w2-w1)*(n*n-1)**2*v**4/n**4*(mu**2*(1-mu**2)/((1-(v*mu)**2)**2*(1/n-v*mu)**2)).sum()/1e5 if v*n<1 else 0
        print(f'v={v} nv={n*v:.3f} rate W={W:.3e}; '+' '.join(f'L={L:.0f}: E={e:.3e} E-LW={e-L*W:+.2e}' for L,e in r)+(f'; bound for every L {C:.3e}' if C else ''))
    print('MB',round(guard.mem()))
