# How long must a strip be? Largest conductivity at 200 nm for contacts of limited reach (Propositions 1 and 2), and for contacts tuned to the length at a finite temperature.
from finite import *
def build(d,cl,x):                                 # contact on one end cell from real parameters: NP 4, TR (along) 7, MP 8
    if cl=='NP': return np.array([[-1j*x[0]**2,x[2]+1j*x[3]],[x[2]-1j*x[3],-1j*x[1]**2]])
    if cl=='TR': C=x[3:].reshape(2,2); return np.array([[x[0],x[1]],[x[1],x[2]]])-1j*C@C.T
    C=np.array([[x[4],0],[x[5]+1j*x[6],x[7]]]); return np.array([[x[0],x[2]+1j*x[3]],[x[2]-1j*x[3],x[1]]])-1j*C@H(C)
NP={'NP':4,'TR':7,'MP':8}
def pair(d,cl,x): m=NP[cl]; return [build(d,cl,x[:m]),build(d,cl,x[m:])]
def start(cl):
    m=NP[cl]; x=rng.normal(size=2*m); i=np.arange(m)<2 if cl=='NP' else np.arange(m)>=(3 if cl=='TR' else 4); i=np.r_[i,i]; x[i]*=np.exp(rng.uniform(-3,.5)); return x
def search(f,cl,ns,it): return max((minimize(lambda x:-f(x),start(cl),method='L-BFGS-B',bounds=[(-2.5,2.5)]*2*NP[cl],options=dict(maxiter=it,eps=1e-6)) for _ in range(ns)),key=lambda o:-o.fun)
# Proposition 1: explicit bound, one momentum per valley
g=lambda h:1/np.sqrt(4*np.exp(-2*h)-1); h=np.linspace(0,.2,2001); test('Proposition 1, slope of 1/g',(np.sqrt(3)*g(h)<=1+1.68*h+1e-12).all() and 5.45*1e4*np.exp(-18)<.01)
x=np.linspace(-.24,.24,241); worst=-9
for i in range(200):
    W=contacts(1,'a',('NP','MP')[i%2])[0]; Z=amplitudes('a',W,x); f=np.log(abs(Z[1]/Z[0]))[:,0,0]/2; F=abs(f).max(); l=abs(np.gradient(f,x)).max(); n=int(100*(1+F+l))+1
    if n<2e6: worst=max(worst,(2*sigma(1,'a',[W],n)[0]*n/(n+2)-1)*n/(2*(1+F+l)))
test('Proposition 1, 200 random contacts, n=100(1+F+l)',worst<1,'(sigma n/M-4/pi)/(allowed excess) at most %.3f'%worst)
print('largest sigma found at 200 nm, in units 4/pi, for contacts whose reach is at most R')
TAB={}
for d,cl in (('a','NP'),('b','NP'),('b','TR')):
    n=rows(d,200)-2; top=1 if d=='a' else KAPPA; o=[]
    for R0 in (2,5,10,20,50,100):
        seen=[0.]
        def f(x):
            W=pair(d,cl,x); s=sigma(1,d,[W],n)[0]*(2 if d=='a' else 1); q=reach(d,W)
            if q<=R0*1.001: seen[0]=max(seen[0],s)
            return s-2*max(0,np.log(max(q,1e-9)/R0))**2
        search(f,cl,6 if cl=='NP' else 5,60 if cl=='NP' else 80); o.append(seen[0])
    TAB[d,cl]=o; print('  %s %s'%(d,cl),' '.join('R=%d nm: %.4f'%(a,b) for a,b in zip((2,5,10,20,50,100),o)),flush=True); mem()
print('largest sigma found when the temperature is part of the search (strips of 13 nm, energies scaled to 200 nm)')
sg=(np.arange(16)+.5)/8-1; u2=np.arange(-16,16,.16)+.03
for T in (1,4):
    for d,cl in (('a','NP'),('b','NP'),('b','TR')):
        M=61 if d=='a' else 106; L=M*A0*(1.5 if d=='a' else np.sqrt(3)/2); E=2*kT*T*np.arctanh(sg)*200/L/HOP
        q=search(lambda x:recursion(d,pair(d,cl,x),M,E,u2,.16).mean(),cl,4 if cl=='NP' else 2,40 if cl=='NP' else 25); print('  %s K, %s %s: %.3f'%(T,d,cl,-q.fun),flush=True)
control('sigma <= ceiling at 200 nm for a reach of 100 nm',TAB['a','NP'][-1]<=1); finish()
