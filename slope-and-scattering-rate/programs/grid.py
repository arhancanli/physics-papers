#!/usr/bin/env python3
"""Program 2: histogram over a grid of the Brillouin zone, finite temperature, no line integrals, no code shared with contour.py.
N = density of states, X = sum of vx^2 delta(E), both smoothed with -df/dE; C = pi N X/n (N for two spins per t and cell, X likewise)."""
import numpy as np, resource
def table(t1,t2=0.,tz=0.,q=0.,M=1600,nz=8,bw=.001):
    nb=16000; H=np.zeros((2,nb)); k=(np.arange(M)+.5)*np.pi/M; zs=(np.arange(nz)+.5)*np.pi/nz if tz else [0.]   # kz c/2 from 0 to pi
    for z in zs:
        h=-2*tz*np.cos(z)
        for i in range(0,M,200):
            x=k[i:i+200,None]; cx,cy=np.cos(x),np.cos(k); d=cx-cy; ff=q+h*np.cos(x/2)*np.cos(k/2)
            E=-2*(cx+cy)-4*t1*cx*cy-2*t2*(np.cos(2*x)+np.cos(2*k))+ff*d*d
            vx=2*np.sin(x)+4*t1*np.sin(x)*cy+4*t2*np.sin(2*x)-2*ff*d*np.sin(x)-.5*h*np.sin(x/2)*np.cos(k/2)*d*d
            vy=2*np.sin(k)+4*t1*cx*np.sin(k)+4*t2*np.sin(2*k)+2*ff*d*np.sin(k)-.5*h*np.cos(x/2)*np.sin(k/2)*d*d
            b=((E+8)/bw).astype(np.int64).ravel(); assert b.min()>=0 and b.max()<nb
            H[0]+=np.bincount(b,minlength=nb); H[1]+=np.bincount(b,weights=(.5*(vx*vx+vy*vy)).ravel(),minlength=nb)
    w=2/(M*M*len(zs)); E=-8+(np.arange(nb)+.5)*bw; return E,H[0]*w/bw,H[1]*w/bw,(np.cumsum(H[0])-.5*H[0])*w
def at(T,mu,kT): x=np.clip((T[0]-mu)/kT,-500,500); f=1/np.cosh(x/2)**2; f/=f.sum(); return f@T[1],f@T[2],f@T[3]
def C(T,ne,n,kT):
    a,b=-4.,3.
    for _ in range(50):
        m=(a+b)/2
        if at(T,m,kT)[2]<ne: a=m
        else: b=m
    N,X,_=at(T,m,kT); return np.pi*N*X/n
if __name__=="__main__":
    K=.0862/160   # kB/t per kelvin, t = 160 meV
    T=table(-.1364,.0682,.0651,nz=12); print("Nd-LSCO .24 (2011.13054)  C at kT/t=.002, 30, 55, 100 K: "+" ".join("%.2f"%C(T,.76,.76,x) for x in(.002,30*K,55*K,100*K))); print("LSCO .26 (2011.13054)     C %.2f, 100 K %.2f"%(C(T,.74,.74,.002),C(T,.74,.74,100*K)))
    T=table(-.12,.06,.07); print("LSCO .26 (1804.08019)     C %.2f"%C(T,.74,.74,.002)); T=table(-.17); print("LSCO .26 (2205.04030)     C %.2f"%C(T,.74,.74,.002))
    for a,b in((-.1/.36,.1),(-.1/.37,.036/.37)): print("Bi2201 .40 (2012.12947)   C %.2f"%C(table(a,b),.6,.6,.002))
    for t1,t2 in((-.3,.1),(-.3,.05),(-.3,0.),(-.25,.05),(-.25,0.),(-.2,.05)):
        A,B=table(t1,t2,0,.075),table(t1,t2,0,-.075); S=(A[0],)+tuple((A[j]+B[j])/2 for j in(1,2,3)); print("Bi2212 .23 t'=%.2f t''=%.2f C %.2f"%(t1,t2,C(S,.77,.77,.004)))
    for r in(.15,.25,.35,.45): T=table(-r,r/2); print("electron-doped t'/t=-%.2f  C %.3f (x=.15) %.3f (x=.17)"%(r,C(T,1.15,.85,.004),C(T,1.17,.83,.004)))
    print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
