# (c) the margin of the feedback Z = MWM without errors, as a function of zeta and alpha;  (d) block (IV): what slots of the length needed there cost.
import numpy as np, sys
from math import *
from scipy.optimize import minimize, brentq
beta=0.25273100985866; sf=lambda om,nu:max([1.5*nu]+[om/2*(nu/2/om+sqrt((nu/2/om)**2*(2*m+1)**2+12-m*(m+1))) for m in(0,1,2)])
def marg(z,al):
    def f(p):
        c1,s=p
        if not 0<c1<=1/12 or not .001<s<5: return 9
        c0=1-6*c1;g=s*c0*c1;om=s*c0*c0-2*z*c0*c1
        if om<=0: return 9
        return -(z*c0*c0/2-z/8/s*(beta-2*c1+6*c1*c1)-sf(om,4*g+2*al*s*c0*c0)-6*s*c1*c1*sf(1,2*al)-6*al*g)
    return max(-minimize(f,x0,method='Nelder-Mead',options=dict(xatol=1e-6,fatol=1e-9,maxiter=600)).fun for x0 in((.047,.14),(.03,.2),(.06,.12),(.01,.15)))
for al in(0.,.017723,.3203): print('(c) alpha %.4f: margin per theta at zeta=1: %.4f, at .7188: %.4f; zero at zeta=%.4f'%(al,marg(1.,al),marg(.7188,al),brentq(lambda z:marg(z,al),.4,1.)))
# block (IV)
t=np.zeros((7,7)); q=lambda i,j,v:(t.__setitem__((i,j),v/64),t.__setitem__((j,i),v/64))
for i,j,v in((0,1,-64),(0,2,27),(0,3,-49),(1,2,-63),(1,3,10),(2,3,-54),(1,5,1),(1,6,35)): 
    q(i,j,v); pi={0:0,1:4,2:5,3:6,4:1,5:2,6:3}
    if {pi[i],pi[j]}!={i,j}: q(pi[i],pi[j],-v)
    print(i,j,v,'->',pi[i],pi[j],-v) if '-v' in sys.argv else None
en=np.array([0,22,-59,-127,-22,59,127])/64; U=265/64; cv=np.array([1,-7/8,11/16,-.5,-7/8,11/16,-.5])
B={k:[s for s in range(128) if bin(s).count('1')==k] for k in range(8)}; ix={k:{s:i for i,s in enumerate(B[k])} for k in B}
def h1(k):
    m=np.zeros((len(B[k]),)*2)
    for c,s in enumerate(B[k]):
        for j in range(7):
            if s>>j&1:
                m[c,c]+=en[j]; u=s^(1<<j); g=(-1)**bin(s&((1<<j)-1)).count('1')
                for i in range(7):
                    if t[i,j] and not u>>i&1: m[ix[k][u|1<<i],c]+=t[i,j]*g*(-1)**bin(u&((1<<i)-1)).count('1')
    return m
def an(k):
    m=np.zeros((len(B[k-1]),len(B[k])))
    for c,s in enumerate(B[k]):
        for j in range(7):
            if s>>j&1: m[ix[k-1][s^(1<<j)],c]+=cv[j]*(-1)**bin(s&((1<<j)-1)).count('1')
    return m
H1={k:h1(k) for k in B}; O={k:np.array([[(s>>i&1)-.5 for i in range(7)] for s in B[k]]) for k in B}; ev={}
def eig(a,b):
    if (a,b) not in ev: ev[a,b]=np.linalg.eigh(np.kron(H1[a],np.eye(len(B[b])))+np.kron(np.eye(len(B[a])),H1[b])+U*np.diag((O[a]@O[b].T).ravel()))
    return ev[a,b]
E3,E4=eig(3,3)[0][0],eig(4,4)[0][0]; Eb=min(E3,E4); print('(d) kernel energies',E3,E4,'next',eig(3,3)[0][1]-Eb,'odd (3,4)',eig(3,4)[0][0]-Eb)
# rho_{up,dn}(u)=<f-|a_up e^-uk a_dn|f+>: a_dn: (4,4)->(4,3); a_up:(4,3)->(3,3)
w,V=eig(4,3); x=V.T@(np.kron(np.eye(len(B[4])),an(4))@eig(4,4)[1][:,0]); yv=V.T@(np.kron(an(4),np.eye(len(B[3]))).T@eig(3,3)[1][:,0]); r=x*yv; e=w-Eb; J0=4*np.einsum('i,j,ij',r,r,1/(e[:,None]+e[None,:]))
ss=e[:,None]+e[None,:]; ze=lambda l:4*np.einsum('i,j,ij',r,r,l/ss-(1-np.exp(-l*ss))/ss**2)/l/J0
print('    J0 %.6f; zeta(ell):'%J0,{l:round(ze(l),3) for l in(1.,1.25,1.5,2.,3.,3.5,4.)})
alp=[]; sg=(0,.25,.5,.75,1.,1.25,1.5,1.75)
for s in sg:
    best=0
    for a,b in((3,3),(4,3),(4,4),(5,4),(5,3),(6,3),(6,4),(3,4),(2,3),(2,4),(3,2),(5,5),(4,2),(4,5),(7,3),(7,4)):
        if a==0: continue
        e0,v0=eig(a,b); e1,v1=eig(a-1,b); A=v1.T@(np.kron(an(a),np.eye(len(B[b])))@v0); best=max(best,np.linalg.norm(np.exp(s*(e1-Eb))[:,None]*A*np.exp(-s*(e0-Eb))[None,:],2))
    alp.append(best)
print('    ||a(s)|| (lower bound, 16 sectors):',{s:'%.3g'%x for s,x in zip(sg,alp)})
la=np.log(alp); fine=np.linspace(0,1.75,701); I=np.cumsum(np.exp(2*np.interp(fine,sg,la)))*.0025; I2={l:np.interp(l/2,fine,I) for l in(1.25,2.,3.,3.5)}
print('    lower estimate of I(ell/2)=int |T_b(s)| >= int |a(s)|^2:',{l:'%.2g'%x for l,x in I2.items()},' 1/(12 I):',{l:'%.2g'%(1/12/x) for l,x in I2.items()})
print('RESULT seven_margin done')
