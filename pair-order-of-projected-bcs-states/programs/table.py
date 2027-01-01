# table.py : pair amplitude per bond F(delta) of the nearest-neighbour state on the square lattice, from rates.txt and the closed bounds of the paper.
import os,math,numpy as np
D=np.loadtxt(os.path.join(os.path.dirname(os.path.abspath(__file__)),"rates.txt")); mu=D[:,0]; n=len(mu); L={w:D[:,w-2] for w in range(3,9)}
lo=np.max([L[w]/w for w in L],axis=0); up=np.min([L[w]/(w-2) for w in L if w>=4],axis=0); assert (lo<=up+1e-12).all()
assert (.5*np.log1p(np.exp(mu)/2)<=lo+1e-9).all() and (up<=np.log1p(2*np.exp(mu))+1e-9).all()      # the two closed bounds lie outside
def strip_low(x):                                                                               # smallest mu1 with a chord slope >= x
    for j in range(1,n):
        if max((lo[j]-up[i])/(mu[j]-mu[i]) for i in range(j))>=x: return x/2*math.exp(-mu[j]/2)
    return 0.
def strip_up(x):
    b=None
    for j in range(n-1):
        if min((up[i]-lo[j])/(mu[i]-mu[j]) for i in range(j+1,n))<=x: b=mu[j]
    return x/2*math.exp(-b/2) if b is not None else 9.
e8=np.gradient(L[8]-L[7],mu); e7=np.gradient(L[7]-L[6],mu); est=lambda x,s: x/2*math.exp(-np.interp(x,s,mu)/2)
print("doping | lower: closed | lower: low density | lower: strips | estimate, width 8 and 7 | upper: strips | upper: closed")
for d in(.9,.8,.7,.6,.5,.4,.3,.2,.15,.1,.05):
    x=(1-d)/2; c=(1-d)/(2*math.sqrt(2))*4**(-1/d); l=.5*math.sqrt(max(0,2*x-14*x*x)); s=strip_low(x); u=strip_up(x); U=.5*math.sqrt(min(d,1-d)); a,b=est(x,e8),est(x,e7)
    assert max(c,l,s)<=a<=min(u,U)
    print("%.2f | %.2e | %.4f | %.4f | %.4f %.4f | %.4f | %.4f"%(d,c,l,s,a,b,u,U))
print("table.py: passed (every estimate lies between all lower and all upper bounds)")
