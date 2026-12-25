import sys,time; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import ewald; ewald.guard(); ewald.limit(); from ewald import *
import bound
from scipy.optimize import brentq
def nax(n,w,r0,point=False):
    ai=4*pi/3+4*pi/(n*n-1)
    def g(k):
        M=Mmat(np.array([[0,0,k]],complex),w,r0)[0]
        if point: M=(M-selfdyn(w,r0)*I3)/s(w*r0)**2
        return ai-M[0,0].real
    return brentq(g,1.02*w,2.2*n*w,xtol=1e-15)/w
print('1 axis index (a6_threshold.py: 1.500246, 1.500984, 1.330099, 1.330396):',[round(nax(n,w,.2),6) for n in (1.5,1.33) for w in (.05,.1)])
for n in (1.5,1.33):            # Draine-Goodman 1993 lattice dispersion relation, point dipoles, propagation along an axis (S=0)
    m=nax(n,.05,.2,True); a0=3/(4*pi)*(n*n-1)/(n*n+2)      # 1/alpha = 1/alpha_CM(m) + (b1+m^2 b2) w^2
    aCM=3/(4*pi)*(m*m-1)/(m*m+2); print('  point dipoles: (1/alpha-1/alpha_CM(m))/w^2 =',round((1/a0-1/aCM)/.05**2,4),' lattice dispersion relation b1+m^2 b2 =',round(-1.8915316+m*m*.1648469,4))
ev=max(np.linalg.eigvalsh(Mmat(np.array([k],complex),1e-6,.2)[0].real)[-1] for k in np.random.default_rng(1).uniform(-pi,pi,(200,3)))
print('2 static matrix: at (pi,pi,0)',np.linalg.eigvalsh(Mmat(np.array([[pi,pi,0]],complex),1e-6,.2)[0].real)[-1],' max over 200 random',ev)
print('3 spectrum, a=0.3 nm, n=1.5 constant, r0=.2, v=.9 : lambda, w, D-FT, bound')
ws=[2*pi*.3/l for l in (700,550,400)]; row=[]
for w in ws:
    d=[float(D(1.5,w,.9,b,.2,8,64)) for b in ((.5,.5),(.3,.1),(.05,.02))]; row.append(d[1]); x=bound.E(w,1.5,.2,.9,2.05/.2)
    print('   w=%.5f'%w,*('%+.2e'%(y-(1-1/1.35**2)) for y in d),'bound %.1e'%x[1],' energy per dw = w*D = %.6f'%(w*d[1]))
print('   exponent of energy per dw between 700 and 400 nm:',np.log(ws[2]*row[2]/ws[0]/row[0])/np.log(ws[2]/ws[0]))
print('4 just above and below the axis threshold, w=.1 n=1.5 (.3,.1):')
vc=1/nax(1.5,.1,.2); print('  ',[(x,'%.3e'%D(1.5,.1,vc*(1+x),(.3,.1),.2,16,400)) for x in (-1e-2,-1e-3,1e-3,1e-2)])
# 5 umklapp light of a slow charge on a lattice path: direct sums, K_z reduced
def Dslow(n,w,v,b,r0,nphi=8,nt=40):
    b=np.array(b,float); ai=4*pi/3+4*pi/(n*n-1); kz=w/v-2*pi*round(w/v/2/pi); s0=n*n*w*w-kz*kz
    if s0<=0: return 0.
    x,g=leggauss(nt); th=pi*(x+1)/2; T0,T1=.3*sqrt(s0),1.8*sqrt(s0); A=(T1-T0)/2; H=.5*sqrt(s0)
    t=T0+A*(1-np.cos(th))-1j*H*np.sin(th); dt=(A*np.sin(th)-1j*H*np.cos(th))*pi/2*g
    F=np.zeros((len(M2),3),complex)
    for i,m in enumerate(M2):     # ball average of the exact field, all atoms: quadrature in the ball
        F[i]=bavg(m-b,w,v,r0)
    tot=0
    for ph in (np.arange(nphi)+.31)*2*pi/nphi:
        Kp=t[:,None]*np.array([np.cos(ph),np.sin(ph)]); K=np.concatenate([Kp,np.full((nt,1),kz)],1)
        f=np.exp(-1j*(Kp@M2.T))@F; fb=(np.exp(-1j*(Kp.conj()@M2.T))@F).conj()
        tot+=((fb*np.linalg.solve(ai*I3-Mmat(K,w,r0),f[...,None])[...,0]).sum(1)*t*dt).sum()*2*pi/nphi
    return tot.imag/(4*pi**3)
xr,gr_=leggauss(16); 
def bavg(d,w,v,r0):
    r=r0*(xr+1)/2; wr=gr_*r0/2; th=(np.arange(24)+.5)*2*pi/24
    p=np.stack([r[:,None]*np.cos(th),r[:,None]*np.sin(th)],-1); W=2*np.sin(w/v*np.sqrt(r0**2-r**2))/(w/v)*r*wr*2*pi/24
    return (Fline(d+p,w,v)*W[:,None,None]).sum((0,1))/(4*pi/3*r0**3)
for w in (.4,.2):
    ve=w/(2*pi-nax(1.5,w,.2)*w); print(f'5 slow charge n=1.5 w={w}: window ends at v=w/(2pi-n w)={ve:.5f}; D at v/ve=1.02,.98,.95 (path (.3,.1), (.5,.5)):',[['%.2e'%Dslow(1.5,w,ve*x,b,.2) for x in (1.02,.98,.95)] for b in ((.3,.1),(.5,.5))])
al=3/(4*pi)*(1.25/4.25); w=2*pi*.3/500; v=.6
print('6 estimate, uncorrelated random atoms: Rayleigh scattering of the evanescent field below threshold, D ~ (16/3) w^3 alpha^2 ln(1/(kappa r0))/v^2 =','%.1e'%(16/3*w**3*al**2*np.log(1/(w*sqrt(1/v**2-1)*.2))/v**2),' alpha/r0^3 at r0=.2, .5:',al/.008,al/.125)
N=2*pi/137.036*(1/400-1/700)*1e7; print('7 water n=1.33, beta=1: photons/cm 400-700 nm',N*(1-1/1.33**2),' energy eV/cm ~',N*(1-1/1.33**2)*(1.7712+3.0996)/2,'; n=1.5 v=.9:',N*(1-1/1.35**2))
print('MB',rss())
