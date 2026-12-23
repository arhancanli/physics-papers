# Table "What the method can give" of the paper: the largest temperature at which the final inequality holds at one single density, for the constants 0.25 (r^-3)
# and 0.30 (fcc, bcc), and the value from reflection positivity at density 1/2 on the square lattice.  Floating point, not certified.
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rawlib import *
def largest(f,hi=1.,n=8):
    lo=0.
    while f(hi)>0 and hi<100: lo,hi=hi,2*hi
    for _ in range(n): m=(lo+hi)/2; lo,hi=(m,hi) if f(m)>0 else (lo,m)
    return lo
for nm,S,th,s in (('sq',Raw2(0),.4,.25),('tri',Raw2(1),.5,.25),('fcc',Raw3('fcc'),.12,.3),('bcc',Raw3('bcc'),.03,.3)):
    for r in (.5,.25,.05,.01):
        T0=th*(2*r)**(1/S.P)/(1-.1*log(2*r)); f=lambda t:min(raw(S,r,min(1.,w-t*T0/S.z*H(r)/r**2),t*T0,s) for w in (0.,.08,.25,.6,1.,1+t*T0/S.z*H(r)/r**2)); k=largest(f); print('reach %s: density %.2f, T proved %.4f, T of the criterion %.3f'%(nm,r,T0,k*T0),flush=True)
    if nm=='sq':
        # reflection positivity at zero field: 1/omega in place of Gamma/(n0 omega); a_q<=sqrt(M/omega)/2+T/(z omega), M=4E at r=1/2 with |<SzSz>|<=G^2 (E in units of z)
        def rp(T,s):
            out=9.
            for E in np.linspace(max(1e-9,.25-T/S.z*H(.5)),.5,25):
                a=(.5*np.sqrt(4*E/S.om)+T/S.z/S.om)*S.w; out=min(out,max(e*(.5-s/4)-(.5-E)-np.maximum(e-S.om,0)@a for e in ETA))
            return out
        print('reflection positivity, square, density 0.50: order up to T=%.2f; at T=0.4 the constant is %.2f'%(largest(lambda T:rp(T,1e-6),n=12),max(x for x in np.arange(.02,1,.02) if rp(.4,x)>0)),flush=True)
print('RESULT reach OK')
