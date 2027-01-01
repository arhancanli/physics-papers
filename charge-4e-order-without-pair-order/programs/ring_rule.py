# The ring rule A(h/4e) <= A(h/2e): where it holds, where a pair-ordered ring breaks it. Classical chains of links, quantum pair rings, constants.
import sys, resource, numpy as np
from scipy.special import ive
from scipy.integrate import quad
bad=0
def amp(F):                                  # Fourier amplitudes at h/2e, h/4e of a function given on a full period
    c=np.abs(np.fft.rfft(F))/len(F)*2; return c[1],c[2]
# constants
I=lambda d:quad(lambda t:2*ive(0,2*t*t)**d/np.sqrt(np.pi),0,np.inf,limit=400)[0]
W=quad(lambda t:2*t*ive(0,t*t)**3,0,np.inf,limit=800)[0]
print('I_2 %.5f  I_3 %.5f  2W_3 %.5f  1/I_2^2 %.4f  1/I_3^2 %.4f  1/artanh(1/5) %.4f  product %.4f  2/ln(5/4) %.4f'%(I(2),I(3),W,I(2)**-2,I(3)**-2,1/np.arctanh(.2),W/np.arctanh(.2),2/np.log(1.25)))
for j,u in((3,.01),(5,.1),(10,.1),(10,1),(20,1)): print('J=%gK U=%gK: 2e below %.2fK, 4e without 2e from %.2fK to %.2fK'%(j,u,(1-I(3)*u**.5)/W,1/np.arctanh(.2),j*(1-2*I(3)*(u/j)**.5)/W))
n=720; a=2*np.pi*np.arange(n)/n; D=(np.arange(n)[:,None]-np.arange(n))%n
# 1. one valley, increasing detector: 3000 random mixtures of arcs, free energy and ring current
rng=np.random.default_rng(3); mn=9; mc=9
for _ in range(3000):
    nu=rng.exponential(size=6)*(rng.random(6)<.5); nu[0]+=1e-3; s=rng.uniform(.01,np.pi,6); F=-sum(v*(np.minimum(a,2*np.pi-a)<t) for v,t in zip(nu,s)); A=amp(F)
    if A[1]>1e-9: mn=min(mn,A[0]/A[1]); mc=min(mc,A[0]/(2*A[1]))
print('1. one valley: smallest (h/2e)/(h/4e) of F %.4f (rule: >= 1), of the ring current dF/dflux %.4f (rule: >= 1/2)'%(mn,mc)); bad+=mn<1-1e-3
# 2. fluctuating 2e ring, Gaussian links: ratio 4 cosh y
for y in(.2,1,3):
    k=np.arange(-60,61); F=-np.log(np.cos(np.outer(a,k))@np.exp(-k*k*y)); A=amp(F); print('2. y=%.1f ratio %.5f, 4cosh y %.5f'%(y,A[0]/A[1],4*np.cosh(y))); bad+=abs(A[0]/A[1]/4/np.cosh(y)-1)>1e-6 or abs(A[0]*np.sinh(y)-1)>1e-6 or abs(A[1]*2*np.sinh(2*y)-1)>1e-6
# 3. THE TRAP: links -E1 cos - E2 cos 2 with pair order in the large (T=0), two valleys on a short ring
def chain0(r,Ls):
    v=(1-np.cos(a))+r*(1-np.cos(2*a)); E=v.copy(); out={}
    for L in range(1,max(Ls)+1):
        if L>1: E=np.min(E[D]+v[None,:],axis=1)
        out[L]=E.copy()
    return out
print('3. T=0, pairs rigid (E1>0). E2/E1 : rings up to this many links show A(h/4e) > A(h/2e); thin-wall estimate .356(1+4r)')
for r in(.25,.5,1,2,5,10,20):
    o=chain0(r,[90]); big=[L for L in o if amp(o[L])[1]>amp(o[L])[0]]; two=[L for L in o if np.any(np.diff(o[L][:n//2+1])<-1e-9)]
    print('   E2/E1=%.2f  A2>A1 up to L=%s  two valleys up to L=%s  A1/A2 at L=6,12,18,24,48: %s'%(r,max(big) if big else '-',max(two) if two else '-',' '.join('%.2f'%(amp(o[L])[0]/amp(o[L])[1]) for L in(6,12,18,24,48))))
def chainT(e1,e2,L):                         # exact classical chain at temperature 1
    w=np.exp(e1*(np.cos(a)-1)+e2*(np.cos(2*a)-1)); c=np.real(np.fft.fft(w)); c/=c[0]; k=np.fft.fftfreq(n,1/n); k=k[np.abs(k)<40].astype(int); Z=np.cos(np.outer(a,k))@(c[k]**L); return -np.log(Z)
print('   at T>0, one channel, ratio A1/A2 of F and decay per link of pair and quartet correlation')
for e1,e2 in((.4,4),(1,4),(2,2),(4,4),(3,0),(3,.5)):
    w=np.exp(e1*np.cos(a)+e2*np.cos(2*a)); c=np.real(np.fft.fft(w)); rr=[(lambda A:A[0]/A[1])(amp(chainT(e1,e2,L))) for L in(6,12,18,24)]
    print('   E1/T=%g E2/T=%g: %s   lambda1 %.3f lambda2 %.3f'%(e1,e2,' '.join('%.3g'%x for x in rr),c[1]/c[0],c[2]/c[0]))
# 4. disorder: chains of different one-valley links, one of them possibly a pi link; average over rings
m=9; 
for _ in range(400):
    Z=None
    for l in range(rng.integers(1,8)):
        s=rng.uniform(.2,np.pi); w=np.exp(rng.uniform(.2,8)*(np.cos(a)-1)) if rng.random()<.6 else 1e-3+(np.minimum(a,2*np.pi-a)<s)
        Z=w if Z is None else np.real(np.fft.ifft(np.fft.fft(Z)*np.fft.fft(w)))
    A=amp(-np.log(np.abs(Z)+1e-300)); m=min(m,A[0]/max(A[1],1e-15))
print('4. 400 disordered chains: smallest ratio %.4f'%m); bad+=m<1-1e-3
F=chainT(5.,0.,6); av=amp(.5*(F+np.roll(F,n//2))); print('   average of many rings, half of them with a pi link: A1 %.1e A2 %.2e (imitates 4e)'%av)
# 5. response that is not monotone: R = bump in F
x=(F-F.min())/(F.max()-F.min()); A=amp(4*x*(1-x)); print('5. non-monotone detector 4F(1-F): ratio %.3f (the rule does not cover it)'%(A[0]/A[1]))
# 6. closed form for two shifted parabolas: pair-ordered ring whose pi wall costs the share d of the parabola height at h/4e
for d in(.05,.1443,.3,.7,1.):
    m=200000; b=(np.arange(m)+.5)*2*np.pi/m; b=np.minimum(b,2*np.pi-b); A=amp(np.minimum(b*b,d*np.pi**2+(np.pi-b)**2)); f=4*np.sin(np.pi*d/2)/abs(np.cos(np.pi*d)); print('6. d=%.4f ratio %.4f formula %.4f'%(d,A[0]/A[1],f)); bad+=abs(A[0]/A[1]-f)>1e-3
# 7. assumptions broken a little: hysteresis (jump late by e of a period), sharp peaks in the response, second harmonic in the links
b=(np.arange(200000)+.5)*2*np.pi/200000-np.pi
for e in(0,.05,.1,.2): x=np.where(b<-np.pi+2*np.pi*e,b+2*np.pi,b); A=amp(x*x); print('7. jump late by %.0f%% of h/2e: ratio of F %.2f'%(100*e,A[0]/A[1]))
from scipy.special import i0e
for g in(.5,2,5,20):
    o=[]
    for r in(0,.05,.1,.2,.25):
        u=np.linspace(0,np.pi,20001); f=(1-np.cos(a))/2; f=f+r*(1-np.cos(2*a))/2; h=np.sqrt(np.clip(1-f/max(1,f.max()),0,1)); R=(i0e(2*g*h)*np.exp(2*g*(h-1)))**-2.; A=amp(R/R.max()); o.append('%.3f'%(A[0]/A[1]))
    print('7. weak spots, E_J/T=%g, second harmonic 0, 5, 10, 20, 25%%: ratio of the resistance %s'%(g,' '.join(o)))
# 8. one valley, F not even: A2 <= 2 A1, and more than A1 is possible
mx=0
for _ in range(20000):
    p=rng.uniform(0,2*np.pi); w=6*rng.random(); u=p+w*rng.random(3); v=p+w+(2*np.pi-w)*rng.random(3)*rng.choice([.05,1.]); gu=rng.dirichlet([.5]*3); gv=rng.dirichlet([.5]*3)
    f=[abs((gu*np.exp(1j*k*u)).sum()-(gv*np.exp(1j*k*v)).sum())/k for k in(1,2)]; mx=max(mx,f[1]/f[0] if f[0]>1e-6 else 0)
f=[abs(np.exp(.05j*k)+np.exp(-.05j*k)-np.exp(.06j*k)-np.exp(-.06j*k))/k for k in(1,2)]
print('8. one valley, not even: largest A2/A1 in 20000 cases %.3f, narrow well beside narrow peak %.3f (bound 2)'%(mx,f[1]/f[0])); bad+=mx>2+1e-9 or f[1]/f[0]>2 or f[1]/f[0]<1.9
# 9. resistance from phase slips W/Z: rises on [0,pi], so the rule holds
mn=9; b=-np.pi+2*np.pi*np.arange(720)/720; G=lambda c,s:sum(np.exp(-(b-c-2*np.pi*k)**2/(4*s)) for k in range(-15,16))
for y in(.1,.3,1.,3.):
    for q in(.5,1.,2.): R=G(np.pi,y*q)/G(0,y); A=amp(R); mn=min(mn,A[0]/A[1]); bad+=bool(np.any(np.diff(R[360:])<=0))
print('9. phase slips: smallest A1/A2 of W/Z %.3f'%mn); bad+=mn<1
# 10. rims 1, 2, 3 islands wide: transfer matrix on 24 angles, sector of total charge 0, 1, 2
def rim(e1,e2,w,n=24):
    t=2*np.pi*np.arange(n)/n; g=np.meshgrid(*[t]*w,indexing='ij'); f=lambda x:e1*(np.cos(x)-1)+e2*(np.cos(2*x)-1); V=np.exp(sum((f(g[i]-g[i+1]) for i in range(w-1)),0*g[0])/2)
    c=np.real(np.fft.fft(np.exp(f(t)))); m=np.meshgrid(*[np.arange(n)]*w,indexing='ij'); M=np.prod(np.meshgrid(*[c]*w,indexing='ij'),axis=0); o=[]
    for k in(0,1,2):
        P=(sum(m)%n)==k; v=np.exp(1j*k*g[0]); l=0
        for _ in range(20000):
            u=V*np.fft.ifftn(P*M*np.fft.fftn(V*v)); s=np.linalg.norm(u); v=u/s
            if abs(s-l)<1e-13*s: break
            l=s
        o.append(s)
    return o[1]/o[0],o[2]/o[0]
for e1,e2 in((1,4),(.4,4)):
    z=[rim(e1,e2,w) for w in(1,2,3)]; print('10. E1/T=%g E2/T=%g, rim 1, 2, 3 islands wide: decay length of pairs %s, of pairs of pairs %s; ratio per link %s'%(e1,e2,' '.join('%.1f'%(-1/np.log(x)) for x,_ in z),' '.join('%.1f'%(-1/np.log(x)) for _,x in z),' '.join('%.3f'%(x/y) for x,y in z)))
    if e1==1: bad+=not(z[0][0]<z[0][1] and z[2][0]>z[2][1])
print('failures',bad,'peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20/(1 if sys.platform=='darwin' else 1/1024))); sys.exit(int(bad>0))
