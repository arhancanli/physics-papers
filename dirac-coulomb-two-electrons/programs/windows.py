# Test of Lemma 9.2 (floating point): norm of 1_I(D)(beta-b(k))1_I(D) for shrinking windows I around k, on a staggered radial grid in a box (kappa = -1 and 1).
import numpy as np, resource
def test(nu,kap,L=80.0,n=700):
    # variable x: r=L*(x)^2 (finer near 0), G at integer, F at half-integer points, symmetric discretisation
    x=np.arange(1,n+1)/(n+1.0); xh=(np.arange(0,n+1)+0.5)/(n+1.0); h=1/(n+1.0)
    r=L*x**2; J=2*L*x; rh=L*xh**2; Jh=2*L*xh
    # h D: G-row: (1-nu/r)G + (-d/dr+kap/r)F ; F-row: (d/dr+kap/r)G+(-1-nu/r)F ; unknowns scaled by sqrt(J)
    M=np.zeros((2*n+1,2*n+1)); iG=lambda i:i; iF=lambda i:n+i
    for i in range(n):
        M[i,i]=1-nu/r[i]
        for j,sg in ((i,-1.0),(i+1,1.0)):
            # F_j at xh[j]; d/dx central: (F_{i+1}-F_i)/h ; average for kap/r
            v=-sg/h/np.sqrt(J[i]*Jh[j])+0.5*kap*0.5*(np.sqrt(J[i]*Jh[j]))*(1/r[i]/1+1/rh[j])/np.sqrt(J[i]*Jh[j])
            M[i,n+j]=v; M[n+j,i]=v
    for j in range(n+1): M[n+j,n+j]=-1-nu/rh[j]
    w,U=np.linalg.eigh(M); b=np.r_[np.ones(n),-np.ones(n+1)]
    B=(U.T*b)@U
    print('nu',nu,'kap',kap,'lowest positive',np.round(w[w>0][:3],5),'exact E1',round(float(np.sqrt(1-nu*nu)),5) if kap==-1 else '')
    f=lambda k:k if abs(k)<1 else 1/k
    for k0 in (-6,-2.0,-1.3,-1.02,1.02,1.3,2.0,6.0):
        s=[]
        for d in (0.4,0.2,0.1,0.05):
            I=np.where((w>k0-d*abs(k0))&(w<k0+d*abs(k0))&(np.abs(w)>=0.9995))[0]
            C=B[np.ix_(I,I)]-np.diag([f(q) for q in w[I]])
            s.append('%.3f(%d)'%(np.linalg.norm(C,2) if len(I) else 0,len(I)))
        print('  k0=%.2f'%k0,' '.join(s))
for nu,kap in ((0.6,-1),(0.8,-1),(0.6,1)): test(nu,kap)
print('RESULT ok maxrss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)
