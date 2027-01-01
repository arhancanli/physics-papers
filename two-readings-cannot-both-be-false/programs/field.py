# plates that are uniform without field; in a field in the plane (angle b) rho_par(x) >= 1 and rho_perp(x) >= 1 everywhere: what do the readings do?
import numpy as np; from common import *
rng=np.random.default_rng(9); n=48; one=np.ones((n,n)); ok=True
def sheet(par,perp,b): c,d=np.cos(b),np.sin(b); p,q=1/par,1/perp; return [p*c*c+q*d*d,p*d*d+q*c*c,(p-q)*c*d]
A,g=square(one,one,0*one); c=[g[0,0],g[n,0],g[n,n],g[0,n]]; R0=readings(A,c)
m=np.arange(1,60,2); strip=lambda a:8/np.pi*(1/(m*np.sinh(np.pi*m*a))).sum(); t=10**.5
print('uniform plate, corners, rho_perp x 10, rho_par unchanged (exact series): reading along the field %.2e of its zero-field value, the other %.2f, van der Pauw value x %.4f'%(t*strip(t)/strip(1),t*strip(1/t)/strip(1),value(t*strip(t),t*strip(1/t))/value(strip(1),strip(1))))
fall=0; lowest=9; least=9; T=200
for _ in range(T):
    par=1+np.abs(np.log(patches(rng,n,rng.uniform(.01,.5)))); perp=1+(patches(rng,n,rng.uniform(.1,1))*rng.uniform(.1,1.5))**2; perp=perp.clip(1,25)
    A,_=square(*sheet(par,perp,rng.uniform(0,np.pi))); R=readings(A,c); v=value(max(R[0],1e-9),max(R[1],1e-9))/value(*R0); fall+=min(R[0]/R0[0],R[1]/R0[1])<.99; least=min(least,R[0]/R0[0],R[1]/R0[1]); lowest=min(lowest,v)
print('%d plates whose local resistivities ALL rise: one reading falls in %d (down to x %.3f); van der Pauw value: smallest x %.4f (never below 1)'%(T,fall,least,lowest)); ok&=fall>20 and lowest>.997
hide=sum(value(*np.maximum(readings(square(*sheet(one*.7,one*rng.uniform(1.5,3),0))[0],c),1e-9))>value(*R0) for _ in range(20)); print('one-sided: rho_par falls by 30 per cent, rho_perp rises: the value still rises in',hide,'of 20'); ok&=hide==20
print('field.py','PASSED' if ok else 'FAILED')
