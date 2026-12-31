# Finite length and temperature: fine integration, a second program (row by row, with energy), Z and Z' of the paper on the lattice, the reach of a contact.
from exact import *
A0=.142; HOP=3000.; kT=.08617                               # bond length in nm, hopping in meV (velocity 0.97e6 m/s)
def rows(d,L): return int(round(L/A0/(1.5 if d=='a' else np.sqrt(3)/2)))
fu=np.arange(-30,30,.02)+.0071
def fine(d,W,n): a=[sigma(1,d,[W],n,u=p,du=.02) for p in np.array_split(fu,3)]; s=sum(x[0] for x in a); f=2 if d=='a' else 1; return s*f,1-sum(x[0]*(1-x[1]) for x in a)/s
def recursion(d,W,M,E=np.zeros(1),u=UU,du=DU):     # second program: row by row, also at energy E (units of the hopping)
    k=(K if d=='a' else 0)+u/(np.sqrt(3)/2*M if d=='a' else M/np.sqrt(3)); h=np.zeros((1,len(k),2,2),complex); V=np.zeros((2,2)); e=np.exp(-1j*k)
    if d=='a': h[0,:,0,1]=1+e; V[1,0]=1
    else: h[0,:,0,1]=1/e; V[0,1]=V[1,0]=1
    h[0,:,1,0]=h[0,:,0,1].conj(); X=E[:,None,None,None]*np.eye(2)-h; m=M//2; L=X-W[0]; R=X-W[1]
    for j in range(1,m): L=X-V.T@inv2(L)@V
    for j in range(M-1,m,-1): R=X-V@inv2(R)@V.T
    sl=X-L; sr=V@inv2(R)@V.T; G=inv2(X-sl-sr); t=1j*(sl-H(sl))@G@(1j*(sr-H(sr)))@H(G); return tr2(t).sum(1)*du/4*(2 if d=='a' else 1)
def change(W,e,cl):                                # every entry of both contacts changed at random by e times the largest entry
    o=[]
    for w in W:
        s=abs(w).max(); g=lambda:rng.normal(size=(2,2))+(0 if cl=='TR' else 1j)*rng.normal(size=(2,2)); q=g(); a,b=np.linalg.eigh(1j*(w-H(w))/2+1e-14*np.eye(2)); C=b*np.sqrt(np.clip(a,0,None)); p=g()
        if cl=='NP': q=q*(1-np.eye(2)); C=np.diag(np.sqrt(np.clip(-np.diag(w).imag,0,None))); p=p*np.eye(2)
        C=C+e*np.sqrt(s)*p; o.append((w+H(w))/2+e*s*(q+H(q))/2-1j*C@H(C))
    return o
def amplitudes(d,W,k):                             # Z and Z' of the paper at the momenta k (from the Dirac point) for contacts on the end cells; shape (k,1,1) or (k,2,2)
    k=np.atleast_1d(k).astype(float); h=np.zeros((len(k),2,2),complex)
    if d=='a': t=1+np.exp(1j*(K+k)); h[:,1,0]=t; h[:,0,1]=t.conj(); return -1j*inv(h+W[0])[:,1:,1:],1j/inv(h+W[1])[:,:1,:1]
    e=np.exp(1j*k); h[:,0,1]=e; h[:,1,0]=e.conj(); z=-e.conj(); q=np.sqrt(z*z-4+0j); l=(z+q)/2; l=np.where(l.imag>0,l,1/l); la=np.stack([l,1/l],1); mu=1/la.conj(); nu=(-1j*(mu[:,0]-1/mu[:,0]))[:,None,None]; r=[]
    for w,p,s in ((W[0],1,1),(W[1],-1,-1)):
        X=h+w; B=np.stack([X[:,:1,1]+mu**p,np.repeat(X[:,1:,1],2,1)],1); A=np.stack([np.repeat(X[:,:1,0],2,1),X[:,1:,0]+la**p],1); r.append(-s*nu*np.diag([1,-1])@inv(B)@A)
    return r
KS=np.concatenate([np.linspace(-.25,-.021,30),np.arange(-.02,.02001,.0004),np.linspace(.021,.25,30)])
def reach(d,W):                                    # reach of the contacts in nm: largest norm of Q^(-1/2) dZ/dk Q^(-1/2), Q=Re Z, over both ends and all momenta near the Dirac point
    h=1e-6; o=0
    for a,b,c in zip(*(amplitudes(d,W,KS+y) for y in (-h,0,h))):
        q,v=np.linalg.eigh((b+H(b))/2); y=v/np.sqrt(np.clip(q,1e-300,None))[:,None,:]; o=max(o,np.linalg.norm(H(y)@(c-a)@y,2,axis=(1,2)).max()/(2*h))
    return o*A0*(np.sqrt(3) if d=='a' else 1.5)
def limitformula(d,W,cls):                         # sigma for infinite length from Z and Z'
    Z,Y=(x[0] for x in amplitudes(d,W,0.)); e=np.exp(UU)
    if d=='a': return (4*Z.real*Y.real/abs(Z/e+e*Y)**2).sum()*DU/2
    p=np.diag(np.exp(1j*K*cls*np.array([1,-1]))); return two(Z[None],(H(p)@Y@p)[None])[0][0]/LIM
