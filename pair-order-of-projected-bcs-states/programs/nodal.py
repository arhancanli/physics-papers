# nodal.py : sum_r |g(r)|^2 = mean of |g_p|^2 for the usual d-wave variational state, g_p = Delta_p/(xi_p+E_p), grids shifted off the nodal lines.
import numpy as np
def mean(L,D,mu,tp,cap):
    px=2*np.pi*(np.arange(L)+.5)/L; py=2*np.pi*np.arange(L)/L; tot=0.; low=9.
    for a in px:
        xi=-2*(np.cos(a)+np.cos(py))-4*tp*np.cos(a)*np.cos(py)-mu; d=D*(np.cos(a)-np.cos(py)); E=np.hypot(xi,d)
        g=np.where(xi>0,abs(d)/(xi+E+1e-300),(E-xi)/abs(d)); tot+=(np.minimum(g,cap)**2).sum(); low=min(low,(1/(1+g*g)).min())
    return tot/L**2,low
print("t = 1, Delta_p = D (cos px - cos py); columns: L, mean |g|^2, smallest u_p^2, mean |g|^2 with v_p^2 <= 1-eta for eta = 0.1, 0.01")
for D,mu,tp,name in((.5,-.5,-.25,"chemical potential inside the band"),(.5,-5.,0.,"chemical potential below the band")):
    print(name,"D =",D,"mu =",mu,"t' =",tp)
    for L in(16,64,256,1024):
        m,lo=mean(L,D,mu,tp,np.inf); print("  %5d  %.4g  %.2e  %.4f  %.4f"%(L,m,lo,mean(L,D,mu,tp,3.)[0],mean(L,D,mu,tp,np.sqrt(99.))[0]))
