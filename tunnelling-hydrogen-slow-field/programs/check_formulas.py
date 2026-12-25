# Floating-point checks of single formulas of the paper (no proof depends on them).
# 1) the identity (2.1), the identity behind (2.2) and the inequality (2.3) for a random function of (u, one transverse coordinate, t), with the Coulomb term;
# 2) positivity of the brackets for the weights of Sections 4.2 and 4.3;  3) S(gamma) = g(gamma)/3, S_b = S(gamma/b)/b, W(y(v')) = T(v');
# 4) condition (B2) by brute force (all release heights, all y) at seven values of gamma, compared with N(p) and M(p) of Lemma 9.1.
# With --control the force of the nucleus enters with the wrong sign; the identity must then fail.
import sys
import numpy as np
from math import *
CONTROL='--control' in sys.argv; bad=[]
def say(name,ok,text): print(('ok   ' if ok else 'FAIL ')+name+': '+text); bad.append(name) if not ok else None
rng=np.random.default_rng(3)
Nu,Nt,Ny=160,96,24; Lu,Lt,Ly=16.,8.,10.
u=3+np.arange(Nu)*Lu/Nu; t=-4+np.arange(Nt)*Lt/Nt; y=-5+np.arange(Ny)*Ly/Ny
U,T,Y=np.meshgrid(u,t,y,indexing='ij')
def der(f,ax,L,n=1):
    N=f.shape[ax];k=2*np.pi*np.fft.fftfreq(N,L/N);sh=[1]*3;sh[ax]=N
    return np.fft.ifft((1j*k.reshape(sh))**n*np.fft.fft(f,axis=ax),axis=ax)
env=np.exp(-((U-11)/1.35)**2-(T/0.75)**2-(Y/1.0)**2)
v=env*(sum((rng.normal()+1j*rng.normal())*(U-11)**a*T**b*Y**c for a in range(3) for b in range(2) for c in range(2)))
F=0.13; f=np.cos(0.2*T); r=np.sqrt(U**2+Y**2); V=-1/r; Vu=(-1 if CONTROL else 1)*U/r**3
k=0.9+0.35*np.sin(0.4*U)+1.1/U; k1=0.14*np.cos(0.4*U)-1.1/U**2; k2=-0.056*np.sin(0.4*U)+2.2/U**3; k3=-0.0224*np.cos(0.4*U)-6.6/U**4
dV=(Lu/Nu)*(Lt/Nt)*(Ly/Ny); I=lambda g: float(np.sum(g).real*dV); n2=lambda g:I(abs(g)**2); pu=lambda g:-1j*der(g,0,Lu)
for mu in (0.,.21):
    kt=-2*mu*T; ktt=-2*mu
    w=pu(v)+1j*k*v
    Pk=0.5*(pu(w)+1j*k*w)-0.5*der(v,2,Ly,2)+(V-F*f*U)*v-1j*der(v,1,Lt)+1j*kt*v
    A=-0.5*der(v,0,Lu,2)-0.5*der(v,2,Ly,2)+(-k**2/2+V-F*f*U)*v-1j*der(v,1,Lt); B=0.5*(pu(k*v)+k*pu(v))+kt*v; d=pu(v); lhs=n2(Pk)
    r1=n2(A)+n2(B)+I(k1*abs(d)**2)+I((k**2*k1+k*(F*f-Vu)-k3/4+ktt)*abs(v)**2)
    say('identity (2.1), mu=%.2f'%mu,abs(lhs-r1)/lhs<1e-10,'relative error %.1e'%(abs(lhs-r1)/lhs))
    if mu==0:
        r2=n2(A)+I((k**2+k1)*abs(d)**2)+I((k**2*k1+k*(F*f-Vu)-k3/4-k1**2/4-k*k2/2)*abs(v)**2)
        say('identity behind (2.2)',abs(lhs-r2)/lhs<1e-10,'relative error %.1e'%(abs(lhs-r2)/lhs))
    s=min(lhs-(I((nu*k**2/2+k1)*abs(d)**2)+I((k**2*k1+k*(F*f-Vu)-k3/4+ktt-nu*(kt**2+abs(k1**2+k*k2)/2))*abs(v)**2)) for nu in np.linspace(0,1,21))
    say('inequality (2.3), mu=%.2f'%mu,s>0,'smallest slack %.2e'%s)
# 2) Section 4.2: outer weight with a smooth join; Section 4.3: inner weight
def outer(rho,F):
    d=rho/400;be=8*rho;c0=rho/50
    y=np.concatenate([np.linspace(.5-3*d,.5+2*rho,400001),np.geomspace(.5+2*rho,1e6,400001)[1:]])
    s=rho/60;X=(rho/2-(1-be)*(y-.5))/s;sg=1/(1+np.exp(-np.clip(X,-700,700)))
    E=c0**2/2/y**4+s*np.logaddexp(0,X);E1=-2*c0**2/y**5-(1-be)*sg;E2=10*c0**2/y**6+(1-be)**2/s*sg*(1-sg);E3=-60*c0**2/y**7-(1-be)**3/s**2*sg*(1-sg)*(1-2*sg)
    k0=np.sqrt(2*E);a1=E1/k0;a2=(E2-a1**2)/k0;a3=(E3-3*a1*a2)/k0;g=4*F/3;k=k0+g/y;ky=a1-g/y**2;kyy=a2+2*g/y**3;kyyy=a3-6*g/y**4
    q=k*(1-be/4+k*ky-F/y**2)-F/4*ky**2-F/2*k*kyy-F**2/4*kyyy
    return (q/(be/4*k)).min(),(F*ky+.75*k**2).min()
for rho,F_ in [(1e-3,1e-9),(1e-3,1e-11),(1e-4,1e-12)]:
    a,b=outer(rho,F_); say('outer weight rho=%g F=%g'%(rho,F_),a>=1 and b>=0,'min q/(beta F k/4) = %.2f, min(k\'+3k^2/4) = %.1e'%(a,b))
for de,e in ((1e-2,1e-4),(1e-3,1e-6)):
    Cd=2*de**-1.5
    for F_ in (1e-9,1e-11):
        M=4/e*50; m=8*np.sqrt(2*e); tau=1e4/np.sqrt(de)*1e2; cc=m/tau**2; nu=min(Cd*F_,1); uu=np.geomspace(M,(0.5-de)/F_,400001); g=1-2*e
        k=np.sqrt(1+2*e-2*g*F_*uu-4/uu); kk=-g*F_+2/uu**2; k1=kk/k; k2=(-4/uu**3-k1**2)/k; k3=(12/uu**4-3*k1*k2)/k
        br=k*kk+k*((1-e)*F_-1/uu**2)-abs(k3)/4-2*cc*F_-nu*((4*cc*tau)**2+abs(4/uu**3)/2)
        say('inner weight delta=%g e=%g F=%g'%(de,e,F_),br.min()>0 and (nu*k*k/2+k1).min()>=0,'min bracket/(F+1/u^2) = %.1e'%(br/(F_+uu**-2)).min())
# 3), 4)
def quad(f,a,b):
    x,w=np.polynomial.legendre.leggauss(60); return .5*(b-a)*np.dot(w,f(.5*(b-a)*x+.5*(b+a)))
S=lambda g: ((1+1/(2*g*g))*asinh(g)-sqrt(1+g*g)/(2*g))/(2*g)
def bracket(g,b,vp):
    a=lambda v:b*np.sinh(g*v)/g
    return 1-a(vp),quad(lambda v:.5*(1-(1-a(vp)+a(v))**2),0,vp)
for g in (.1,.4,.9,1.2,1.5,1.7,1.9):
    al=g*g/(2+(2.7-g/2)*g*g);b=1-g*g/25
    e1=abs(quad(lambda v:.5*(1-np.sinh(g*v)**2/g/g),0,asinh(g)/g)-S(g)); e2=abs(quad(lambda v:.5*(1-b*b*np.sinh(g*v)**2/g/g),0,asinh(g/b)/g)-S(g/b)/b)
    vp=asinh(g*(1-al))/g;yc=quad(lambda v:al+np.sinh(g*v)/g,0,vp);sl,ic=bracket(g,1.,vp);Wc=sl*yc+ic
    vK=asinh(g/b)/g;L=[bracket(g,b,v) for v in np.linspace(0,vK,1500)];A=np.array([l[0] for l in L]);B=np.array([l[1] for l in L])
    ys=np.concatenate([np.linspace(yc,yc+al*al/2/b,400),np.linspace(yc+al*al/2/b,6,200)]);K0=Wc+(al**3-np.maximum(al*al-2*b*(ys-yc),0)**1.5)/3/b
    m1=(np.array([(A*z+B).min() for z in ys])-K0).min()
    m2=(A*yc+B-Wc-np.maximum(al-A,0)**2*(2*al+A)/6/b).min()
    say('condition (B2) gamma=%.1f'%g,m1>0 and m2>0 and max(e1,e2)<1e-12 and abs(m1-m2)<3e-6,'margin by brute force %.6f, min of N(p), M(p) %.6f; S_b-Xi = %.5f'%(m1,m2,S(g/b)/b-K0.max()))
print('RESULT check_formulas '+('FAIL' if bad else 'PASSED')); sys.exit(1 if bad else 0)
