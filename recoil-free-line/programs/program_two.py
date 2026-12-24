# Program two, written separately with other methods. Floating point (numpy only, below 100 MB, about half a minute). Units hbar = k_B = 1 unless SI is written.
#  1  averages over the torus on shifted grids with extrapolation: W_3, J_3, J_2, iron-like example, |S(t)| of harmonic crystals
#  2  the inequality for the cosine: pointwise, and on random laws
#  3  two anharmonic atoms between two walls (three springs), products of oscillator functions, times and imaginary times by direct evolution
import resource, sys
import numpy as np
fails=[]; count=0
def need(ok,*what):
    global count; count+=1
    if not bool(ok): fails.append(what); print('CHECK FAILED',*what)

# ---- 1. grid averages; f is a function of e(theta); the grid theta = (j+1/2) 2 pi/n uses the symmetry theta -> -theta
def grid(f,d,n):
    c=2-2*np.cos((np.arange(n//2)+.5)*2*np.pi/n); s=np.add.outer(c,c) if d>1 else c
    if d<3: return float(np.mean(f(s)))
    return float(np.mean([np.mean(f(s+z)) for z in c]))
def average(f,d,powers,n0):                              # removes the terms h^p, p in powers, from the error of the grid average
    v=[grid(f,d,n0*2**i) for i in range(len(powers)+1)]
    for p in powers: v=[(2**p*b-a)/(2**p-1) for a,b in zip(v,v[1:])]
    return v[0]
W3=average(lambda e:1/e,3,(1,3,5),16); J3=average(lambda e:e**-.5,3,(2,4,6),16); J2=average(lambda e:e**-.5,2,(1,3,5),32)
print('CONST W3=%.6f J3=%.5f J2=%.5f'%(W3,J3,J2))
def S(d,T,t,n):
    f=lambda e:(1/np.tanh(np.sqrt(e)/(2*T)) if T else 1)*(1-np.cos(np.sqrt(e)*t))/(2*np.sqrt(e)); return np.exp(-grid(f,d,n))
for T in (0.,.7):
    for d,n in ((1,4000),(2,400),(3,120)): print('S T=%.1f d=%d '%(T,d)+' '.join('%g:%.4f'%(t,S(d,T,t,n)) for t in (1,5,10,20,40)))
hbar,kB=6.62607015e-34/(2*np.pi),1.380649e-23; mass=56.9354*1.66053906660e-27; m=33.; k=14412.5*1.602176634e-19/(hbar*299792458)
for T in (0,100,300,600):
    w=lambda e:np.sqrt(m*e/mass); g=(lambda e:hbar/(2*mass*w(e))) if T==0 else (lambda e:hbar/(2*mass*w(e)*np.tanh(hbar*w(e)/(2*kB*T))))
    x=k*np.sqrt(average(g,3,(2,4,6) if T==0 else (1,3,5),16)); y=k*np.sqrt(hbar*J3/(2*np.sqrt(m*mass))+kB*T*W3/m)
    print('IRON T=%d ksigma=%.4f cos2=%.4f gauss=%.4f | explicit bound ksigma=%.4f cos2=%.4f'%(T,x,np.cos(x)**2,np.exp(-x*x),y,np.cos(y)**2))

# ---- 2. cos y >= cos s - (sin s/2s)(y^2 - s^2), and |E exp(iY)| >= cos(standard deviation)
s=np.linspace(1e-3,np.pi/2,300); y=np.linspace(0,50,8001); gap=min(float((np.cos(y)-np.cos(a)+np.sin(a)/(2*a)*(y*y-a*a)).min()) for a in s)
rng=np.random.default_rng(7); worst=9.
for _ in range(15000):
    n=rng.integers(2,7); z=rng.normal(size=n)*rng.exponential(1.5); p=rng.dirichlet(np.ones(n)*.6); sd=np.sqrt(p@(z-p@z)**2)
    if sd<=np.pi/2: worst=min(worst,abs(p@np.exp(1j*z))-np.cos(sd))
print('COSINE pointwise %.1e, random laws %.1e'%(gap,worst)); need(gap>-1e-10,'cosine'); need(worst>-1e-12,'laws')

# ---- 3. H = p1^2/2M1 + p2^2/2M2 + V(q1) + V(q2-q1) + V(-q2)
D=np.array([[2.,-1.],[-1.,2.]]); low={}
def lower(name,value): low[name]=min(low.get(name,9.),float(value)); need(value>-1e-6,name,value)
def pair(name,V,m,K,M1,M2,beta,momenta,mixture,n=20,big=54,w0=1.7):
    up=np.sqrt(np.arange(1,big)); a=np.diag(up,1); f=[]
    for M in (M1,M2):
        q=(a+a.T)/np.sqrt(2*M*w0); r=(a-a.T)*np.sqrt(M*w0/2); nodes,U=np.linalg.eigh(q); f.append((nodes,U[:n],-(r@r)[:n,:n]/(2*M),r[:n,:n]))   # p = -i r
    (x1,B1,T1,r1),(x2,B2,T2,r2)=f; one=np.eye(n)
    pot=V(x1)[:,None]+V(x2[None,:]-x1[:,None])+V(-x2)[None,:]
    L1=np.einsum('ia,ja->ija',B1,B1).reshape(n*n,big); L2=np.einsum('ib,jb->ijb',B2,B2).reshape(n*n,big)
    H=(L1@pot@L2.T).reshape(n,n,n,n).transpose(0,2,1,3).reshape(n*n,n*n)+np.kron(T1,one)+np.kron(one,T2)
    E,Y=np.linalg.eigh(H); keep=int(min((E-E[0]<32/beta).sum(),.62*n*n)); E=E[:keep]-E[0]; Y=Y[:,:keep]; rho=np.exp(-beta*E); rho/=rho.sum()
    first=lambda O: Y.T@np.einsum('ij,jbm->ibm',O,Y.reshape(n,n,-1)).reshape(n*n,-1)                          # operator on atom 1
    Mm=min(M1,M2); l,Q=np.linalg.eigh(D*m/Mm); w=np.sqrt(l); sig=float((Q[0]**2/np.tanh(beta*w/2)/(2*Mm*w)).sum()); Gr=float(np.linalg.inv(D)[0,0])/m
    q1=first((B1*x1)@B1.T); lower('variance',sig-(rho@np.einsum('ij,ji->i',q1,q1)-(rho@np.diag(q1))**2))
    g=np.linalg.solve(D,[1.,0.]); kin=M1*g[0]**2+M2*g[1]**2; om=E[:,None]-E[None,:]
    nodes,wt=np.polynomial.legendre.leggauss(40); taus=beta*(nodes+1)/2
    heat=np.zeros_like(om)                                                                                     # integral over the imaginary times by quadrature
    for c,t in zip(wt,taus): heat+=beta/2*c*np.exp(-t*E)[:,None]*(np.exp(-(beta-t)*E)/np.exp(-beta*E).sum())[None,:]
    for k in momenta:
        A=first((B1*np.exp(1j*k*x1))@B1.T); a2=abs(rho@np.diag(A))**2; W=np.abs(A)**2
        zero=float((W*rho[None,:])[np.abs(om)<1e-9].sum()); lower('weight',zero-a2)
        circle=float((W*heat).sum())/beta
        lower('static',k*k*Gr/beta-(circle-a2))
        if k*np.sqrt(sig)<np.pi/2: lower('cos',a2-np.cos(k*np.sqrt(sig))**2)
        if mixture: lower('mix',a2-np.exp(-k*k*sig))
        if K:
            for e in (1e-9,.02,.05,.1,.2,.5,1.,2.):
                part=float((W*heat)[np.abs(om)<=e].sum())
                num=max(0.,k*g[0]*np.sqrt(a2)-e*np.sqrt(kin*beta))**2/(K*float(g@D@g)); lower('window',k*k*Gr-num-(part-beta*a2))
    # identity <[X_f,X]> = i (P_f,X)~ for f = atom 1, X = A* A(t)
    k,t=.8,.7; A=first((B1*np.exp(1j*k*x1))@B1.T); At=np.exp(1j*E*t)[:,None]*A*np.exp(-1j*E*t)[None,:]; X=A.conj().T@At
    left=M1*(rho@np.diag(q1@X-X@q1)); p1=-1j*first(r1); right=0
    for c,tt in zip(wt,taus): right+=1j*beta/2*c*np.einsum('ij,ij,j,i->',p1.conj(),X,np.exp(-(beta-tt)*E),np.exp(-tt*E))/np.exp(-beta*E).sum()
    need(abs(left-right)<2e-3,'identity',name,beta,abs(left-right)); return abs(left-right)
res=[]; ks=(.3,.7,1.1,1.6)
for beta in (1.,3.):
    res.append(pair('quartic',lambda x:.5*x*x+.1*x**4,1.,None,1.,1.7,beta,ks,False))
    res.append(pair('sine',lambda x:.8*x*x+.6*np.sin(x),1.,2.2,1.3,1.,beta,ks,False))
    res.append(pair('root',lambda x:.5*x*x+np.sqrt(1+x*x),1.,2.,1.,1.,beta,ks,True))
print('TWO-ATOM smallest margins:',' '.join('%s=%.2e'%z for z in low.items()),' largest defect of the identity %.1e'%max(res))
print('tests',count,'peak memory MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(10**6 if sys.platform=='darwin' else 1000))
print('RESULT','PASS' if not fails else 'FAIL','failures',len(fails)); sys.exit(bool(fails))
