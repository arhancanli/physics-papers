"""What a good uniform leg (zT = 1) loses in the two-wire reading. Arithmetic with ASSUMED contact values, no measurement.
reading/zT = [1/(1+2 rc/(rho L))] [1/(1+2 rt kappa/L)] [tanh(m)/m], m^2 = 4 h L^2/(kappa w), h = 4 x 5.67e-8 T^3 (black side faces, surroundings at the sink temperature)."""
import numpy as np
rho,kap,w=1e-5,1.5,2e-3
def share(L,rc,rt,T): m=np.sqrt(4*4*5.67e-8*T**3*L*L/(kap*w)); return 1/(1+2*rc/(rho*L)),1/(1+2*rt*kap/L),np.tanh(m)/m
def chain(L,rc,rt,T,n=4000):
    """the same by a chain of n cells with a contact at each end; heat loss from each cell to the sink temperature"""
    h=4*5.67e-8*T**3; K=np.r_[1/(rt+L/n/kap/2),np.full(n-1,kap*n/L),1/(rt+L/n/kap/2)]; l=np.full(n,4*h*L/n/w); d=K[:-1]+K[1:]+l; r=np.zeros(n); r[0]=K[0]
    c=np.zeros(n); x=np.zeros(n); c[0]=-K[1]/d[0]; x[0]=r[0]/d[0]                       # Thomas algorithm, heater = 1, sink = 0
    for i in range(1,n): q=d[i]+K[i]*c[i-1]; c[i]=-K[i+1]/q; x[i]=(r[i]+K[i]*x[i-1])/q
    for i in range(n-2,-1,-1): x[i]-=c[i]*x[i+1]
    V=x[0]+(1-x[0])/(1)*0-x[-1]; P=K[0]*(1-x[0]); q0=P; end=x[0]+q0*L/n/kap/2; lo=x[-1]-x[-1]*K[-1]*L/n/kap/2
    return (end-lo)**2/(P*(rho*L+2*rc))*rho*kap                                          # V = S x (drop inside the leg)
print('assumed: resistivity 10 microohm metre, heat conductivity 1.5 W/(m K), side faces black, leg 2 mm x 2 mm'); ok=True
for T,rc,rt in ((300,1e-9,1e-5),(300,1e-8,1e-4),(800,1e-9,1e-5)):
    for L in (1e-3,3e-3,1e-2):
        f=share(L,rc,rt,T); p=np.prod(f); q=chain(L,rc,rt,T); ok&=abs(p-q)<.03
        print('T %d K  rc %.0e ohm m2  rt %.0e m2K/W  L %4.1f mm: electrical %.3f  thermal %.3f  side loss %.3f  product %.3f  chain %.3f'%(T,rc,rt,L*1e3,*f,p,q))
for rc in (1e-10,1e-9): print('film 1 micrometre, current across, rc %.0e: %.4f'%(rc,share(1e-6,rc,0,1.)[0]))
for t in (1e-7,1e-6): print('film %.1f micrometre along 0.5 mm of substrate with 1 W/(m K): heat share %.5f'%(t*1e6,t*kap/(t*kap+5e-4)))
bad=abs(share(3e-3,1e-8,1e-4,300)[0]-chain(3e-3,1e-8,1e-4,300))>.03                      # control: forgetting heat contacts and losses
print('control (only the electrical contact counted) is off by more than .03, as it must be:',bad); print('legs.py','PASSED' if ok and bad else 'FAILED')
