#!/usr/bin/env python3
"""Program 3: the procedure inside the model of arXiv:2011.13054 (Nd-LSCO, p = .24) only. Written separately from contour.py and grid.py, no shared code.
Lines around (0,0) in polar form (bisection), a field by exact exponential steps along the orbit, and a thermal sum -df/dE over the zone.
The four printed isotropic rates (6, 12, 20, 25 K) are fitted here by a straight line."""
import sys, numpy as np, resource
hb=1.054571817e-34; e=1.602176634e-19; kB=1.380649e-23; me=9.1093837e-31
peak=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
t=.160; tp,tpp,tz,mu=-.1364,.0682,.0651,-.8243; a=3.75e-10; d=6.6e-10
def eps(x,y,z):  # units t, minus mu
    return -2*(np.cos(x)+np.cos(y))-4*tp*np.cos(x)*np.cos(y)-2*tpp*(np.cos(2*x)+np.cos(2*y))-2*tz*np.cos(x/2)*np.cos(y/2)*np.cos(z)*(np.cos(x)-np.cos(y))**2-mu
def grad(x,y,z):
    h=1e-5; return (eps(x+h,y,z)-eps(x-h,y,z))/2/h,(eps(x,y+h,z)-eps(x,y-h,z))/2/h
Np=3600; Nz=24
ph=(np.arange(Np)+.5)*2*np.pi/Np; z=(np.arange(Nz)+.5)*2*np.pi/Nz   # z = kz c/2, full period
P,Z=np.meshgrid(ph,z); c,s=np.cos(P),np.sin(P)
# first root of eps along the ray, inside the zone
rm=np.pi/np.maximum(abs(c),abs(s)); lo=np.zeros_like(P); hi=rm.copy()
assert (eps(hi*c,hi*s,Z)>0).all(), 'line not closed around (0,0)'
for _ in range(60):
    m=(lo+hi)/2; b=eps(m*c,m*s,Z)>0; hi=np.where(b,m,hi); lo=np.where(b,lo,m)
k=(lo+hi)/2; x,y=k*c,k*s; gx,gy=grad(x,y,Z); gr=gx*c+gy*s; assert (gr>0).all()
ds=k/gr*(2*np.pi/Np)          # dl/|grad|
v2=gx**2+gy**2
A=.5*(k**2).sum(1)*(2*np.pi/Np); D=ds.sum()/Nz; n=A.mean()/(2*np.pi**2)
mstar=hb**2*D/(2*np.pi)/(t*e)/a**2
K=(v2*ds).sum()/Nz; C=K*D/(4*np.pi*A.mean())
Lk=(np.sqrt(v2)*ds).sum(1)
print('n %.4f  m*/me %.3f  C %.4f  kappa-1 %.2e  A(4pi2 units) %.4f..%.4f  L2/4piA(mean) %.3f'%(n,mstar/me,C,A.mean()/np.sqrt(A).mean()**2-1,A.min()/4/np.pi**2,A.max()/4/np.pi**2,(Lk.mean())**2/4/np.pi/A.mean()))
Ti=np.array([6,12,20,25.]); 
import sys
G=np.array([9.628,10.663,11.937,12.595])   # printed, per ps
b1,b0=np.polyfit(Ti,G,1); al=hb*b1*1e12/kB
print('line through the isotropic rates: %.3f + %.4f T, alpha %.3f ; end points only %.3f'%(b0,b1,al,hb*(G[-1]-G[0])/(Ti[-1]-Ti[0])*1e12/kB))
ani=63.8*abs(np.cos(2*P))**12
def rho(T,B=0.,line=True,giso=None):
    g=((b0+b1*T) if giso is None else giso)+ani; pre=e**2/(2*np.pi**2*hb)*(t*e/hb)*1e-12   # v=grad t a/hbar ; sigma=e2/(2pi2 hbar) oint v tau dl
    if B==0: return 1/(pre*(v2*ds/g).sum()/Nz/2)
    # gamma f + b df/ds = v; time step dt = hbar^2 ds/(e B t a^2)
    dt=hb**2*ds/(e*B*t*e*a**2)*1e12; q=np.exp(-g*dt); w=(1-q)/g
    out=[]
    for comp in (gx,gy):
        f=np.zeros(Nz)
        for it in range(2):
            F=np.empty_like(P); 
            for j in range(Np): 
                new=f*q[:,j]+comp[:,j]*w[:,j]; F[:,j]=(f+new)/2; f=new
            if it==0: f=f/(1-np.exp(-(g*dt).sum(1)))
        out.append(F)
    sxx=pre*(gx*out[0]*ds).sum()/Nz; sxy=pre*(gx*out[1]*ds).sum()/Nz
    return sxx/(sxx**2+sxy**2)
est=lambda sl: hb/kB*(n/a**2)*e**2/mstar*sl
for B in (0.,33.):
    r=np.array([rho(T,B) for T in Ti]); sl=np.polyfit(Ti,r,1)[0]
    print('B=%2d rho muOhm cm'%B,np.round(r*d*1e8,2),'slope %.3f Ohm/K/layer = %.4f muOhm cm/K, 6-25 K: alpha_read %.4f'%(sl,sl*d*1e8,est(sl)))
    for w in ((6,12),(20,25),(20,70),(50,100),(200,300)):
        if B==0: print('   window',w,'alpha_read %.3f'%est((rho(w[1])-rho(w[0]))/(w[1]-w[0])))
r=np.array([rho(T,0,giso=g) for T,g in zip(Ti,G)]); print('with the four rates themselves: alpha_read fit %.4f, end points %.4f'%(est(np.polyfit(Ti,r,1)[0]),est((r[-1]-r[0])/(Ti[-1]-Ti[0]))))
V=v2*ds
for T in (0,25,50,100):
    g=b0+b1*T+ani; F=((V/g**2).sum()/V.sum())/((V/g).sum()/V.sum())**2; R=e**2*(n/a**2)*rho(T)/mstar*1e-12; gD=(g*ds).sum()/ds.sum()
    print('T %3d F %.4f F/C %.3f R %.2f <g>_D %.2f'%(T,F,F/C,R,gD))
q=(b0+63.8)/b0; print('q %.2f window %.3f..%.3f'%(q,est(np.polyfit(Ti,[rho(T) for T in Ti],1)[0])*C*4*q/(1+q)**2,est(np.polyfit(Ti,[rho(T) for T in Ti],1)[0])*C))
for cc in (0,.43,1,1.72):
    f=lambda T:1/(e**2/(4*np.pi**2*hb)*(t*e/hb)*1e-12*(V/(b1*T+cc*(b0+ani))).sum()/Nz)
    print('elastic x',cc,'alpha_read 20-70 K: %.3f'%est((f(70)-f(20))/50))

N=4000; u=(np.arange(N)+.5)*np.pi/N
def thermal(Ts):
    acc={T:np.zeros(3) for T in Ts}; nb=200; nz=4
    for i in range(0,N,nb):
        X,Y=np.meshgrid(u,u[i:i+nb]); an=63.8*abs(np.cos(2*np.arctan2(Y,X)))**12
        for zz in (np.arange(nz)+.5)*np.pi/nz:
            E=eps(X,Y,zz); hx,hy=grad(X,Y,zz); vv=(hx**2+hy**2)/2
            for T in Ts:
                kt=kB*T/(t*e); xx=np.clip(E/kt,-60,60); fd=1/(4*kt*np.cosh(xx/2)**2); nn=1/(np.exp(xx)+1)
                acc[T]+=np.array([nn.mean(),fd.mean(),(fd*vv/(b0+b1*T+an)).mean()])/nz*nb/N
    return acc
Ts=(6,12,20,25,30,55,100); ac=thermal(Ts); rr=[]
for T in Ts:
    nn,ds_,sg=ac[T]; nT=2*nn; ms=hb**2*np.pi*2*ds_/(t*e)/a**2; r=1/(2*e**2/hb**2*(t*e)*1e-12*sg); rr.append(r)   # sigma_layer = 2 e2/hbar2 t <(-f') v2 tau>
    print('thermal T %3d n %.4f m* %.3f rho %.2f muOhm cm R %.2f/ps'%(T,nT,ms/me,r*d*1e8,(nT/a**2)*e**2*r/ms*1e-12))
sl2=np.polyfit(Ti,rr[:4],1)[0]; print('thermal broadening included, 6-25 K: slope %.3f, alpha_read with m*(T=0) %.3f'%(sl2,est(sl2)))
main=est(np.polyfit(Ti,[rho(T) for T in Ti],1)[0]); assert abs(main-.614)<.003 and abs(al-1.198)<.002 and abs(est(sl2)-main)<.01 and C>1 and peak()<280
print('MODEL TEST PASSED: read %.2f, put in %.2f ; peak MB %.0f'%(main,al,peak()))
