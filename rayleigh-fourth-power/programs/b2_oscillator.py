# b2: oscillator atom, dipole approximation, 3D transverse field with Gaussian cutoff: exact elastic cross-section, any coupling
# H=(p+gA(0))^2+Om^2 x^2/4+Hf.  Closed form D(w)=Om^2-w^2(1+2g^2J(w)); independent: normal modes of the discretised field.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np
from scipy.integrate import quad
Om=1.0; Lam=3.0; k0=1/(2*np.pi**2)          # kappa(0)^2
K=lambda k:k0*np.exp(-k*k/Lam**2)
def J(w):
    pv=quad(K,0,40)[0]+w*w*(quad(lambda k:(K(k)-K(w))/(k*k-w*w) if abs(k-w)>1e-9 else -K(w)/Lam**2,0,2*w+1,points=[w],limit=400)[0]+quad(lambda k:(K(k)-K(w))/(k*k-w*w),2*w+1,np.inf,limit=400)[0])
    return (2/3)*4*np.pi*(pv+0.5j*np.pi*w*K(w))
def sig(w,g):                               # sigma/l^2 * alpha^2 : (2pi)^4 k^2 * |g^2 w kappa^2/D|^2 *8pi/3
    D=Om**2-w*w*(1+2*g*g*J(w)); return (2*np.pi)**4*w*w*abs(g*g*w*K(w)/D)**2*8*np.pi/3, D
ws=np.geomspace(0.01,0.1,11)
print('A1: M(0)=2/Om^2=',2/Om**2,' cross-section / [(8pi/3) g^4 w^4 M(0)^2]; slope d ln sigma/d ln w over the decade 0.01..0.1')
for g in (6.24e-4,0.1,0.6,2.0):
    s=np.array([sig(w,g)[0] for w in ws]); r=s/((8*np.pi/3)*g**4*ws**4*4/Om**4)
    print(' g=%-8g ratio at w=.01,.0316,.1: %.6f %.6f %.6f  slope %.4f  slope(0.01..0.02) %.5f'%(g,r[0],r[5],r[10],np.polyfit(np.log(ws),np.log(s),1)[0],np.polyfit(np.log(ws[:4]),np.log(s[:4]),1)[0]))
csv=open(os.path.join(OUT,'oscillator.csv'),'w'); csv.write('g,w,ratio_to_law\n')
for g in (0.1,0.6,2.0):
    for w in np.geomspace(0.01,0.32,14): csv.write('%g,%.6e,%.8e\n'%(g,w,sig(w,g)[0]/((8*np.pi/3)*g**4*w**4*4/Om**4)))
csv.close()
print('A2: contact (Thomson) term alone / true, at w=.1,.03,.01:',[ '%.3g'%((2/( (2/Om**2)*w*w))**2) for w in (.1,.03,.01)])
print('A3: normal modes of the discretised field: phase shift per w^3 against (2/3)g^2 M(w) kappa^2/kappa(0)^2')
n=1200; dk=0.01; k=dk*np.arange(1,n+1)
for g in (0.1,0.6):
    G2=(4*np.pi/3)*K(k)*k*dk; c=np.sqrt(G2*2*k)
    M=np.zeros((n+1,n+1)); M[0,0]=Om**2; M[0,1:]=M[1:,0]=np.sqrt(2)*Om*g*c; M[1:,1:]=2*g*g*np.outer(c,c); M[np.arange(1,n+1),np.arange(1,n+1)]+=k*k
    ev=np.sqrt(np.linalg.eigvalsh(M))
    for j in (2,5,10,20):
        w=ev[j-1]; de=-np.pi*(w-k[j-1])/dk; D=sig(w,g)[1]; ex=np.angle(1/D)
        print('  g=%.1f w=%.4f  delta(modes) %.6e  delta(exact) %.6e  (2/3)g^2w^3M(w)K/K0 %.6e'%(g,w,de,ex,(2/3)*g*g*w**3*2/(Om**2-w*w)*K(w)/k0))
print('rss %.0f MB'%rss())
