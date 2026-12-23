# Tests in floating point (they can refute, they prove nothing); no code shared with exact_small.py.
# With the word control: slightly stronger statements, which must be violated; then the output is REFUSED and the exit status 1.
# usage: small_systems.py pendulum | item | plaquette K (K=0..5) | rotors | control
import sys; CONTROL='control' in sys.argv[1:]; PART=sys.argv[1] if len(sys.argv)>1 else 'pendulum'; CASE=int(sys.argv[2]) if len(sys.argv)>2 else 0
import numpy as np, itertools, resource
from numpy.linalg import eigh
bad=0
def rep(n,c,*v):
    global bad; bad+=(not c); print(('ok   ' if c else 'BAD  ')+n,*[f'{x:.6g}' for x in v])
# pendulum on the circle
def pend(lam,th=0.,c1=1,c2=1,n=None):
    n=n or int(12+6*lam**.5+3); k=np.arange(-n,n+1)
    h=np.diag(c1*(k+th/(2*np.pi))**2/(2*lam)+c2*lam)-c2*lam/2*(np.eye(2*n+1,k=1)+np.eye(2*n+1,k=-1)); return h
if PART in ('pendulum','control'):
    w=1e9; w2=1e9; w3=-1e9
    for lam in [.02,.05,.1,.2,.3,.5,.8,1,1.5,2,3,5,10,30,100,1000]:
        e=np.linalg.eigvalsh(pend(lam)); w=min(w,e[0]-(.5-1/(8*lam))); w3=max(w3,e[0]-.5); w2=min(w2,e[1]-e[0]-(1-5/(8*lam)))
    rep('pendulum: E0>=1/2-1/(8lam), E0<=1/2, gap>=1-5/(8lam): slacks',w>-1e-9 and w3<1e-9 and w2>-1e-9,w,-w3,w2)
    if CONTROL:
        r=[]
        for lam in [3,10,100]:
            e=np.linalg.eigvalsh(pend(lam)); r+=[e[0]<.5-1/(64*lam), e[1]-e[0]<1-1/(16*lam), np.linalg.eigvalsh(pend(lam,0,1,.5))[0]<.75*e[0]]
        print('violated:',sum(r),'of',len(r)); print('REFUSED' if all(r) else 'NOT REFUSED'); raise SystemExit(1 if all(r) else 0)
    w=1e9
    for lam in [.3,1,5,30]:
        e0=np.linalg.eigvalsh(pend(lam))[0]
        for c1 in [.1,.4,.8,1]:
            for c2 in [.05,.3,.9,1]:
                for th in [0,1,3]: w=min(w,np.linalg.eigvalsh(pend(lam,th,c1,c2))[0]-min(c1,c2)*e0)
    rep('pendulum with weights: E(c1,c2,theta)>=min(c) E0: slack',w>-1e-9,w)
    # paths that touch the cut
    worst=0
    for lam in [3,6,12,20]:
        kap=.5*(-1/(2*lam)+np.sqrt(1/(4*lam**2)+4))*.9999
        n=int(12+8*lam**.5); x=np.linspace(-np.pi,np.pi,201); k=np.arange(-n,n+1)
        e,v=eigh(pend(lam,n=n)); F=np.exp(1j*np.outer(x,k))/np.sqrt(2*np.pi); one=np.zeros(2*n+1); one[n]=np.sqrt(2*np.pi)
        m=np.arange(1,4*n+1); y=x+np.pi; S=np.sin(np.outer(y,m)/2)/np.sqrt(np.pi)
        hd=np.diag(m**2/(8*lam)+lam); 
        for i in range(len(m)):
            for j in range(len(m)):
                # V=lam(1+cos y)
                if abs(i-j)==2: hd[i,j]+=lam/2
                if m[i]+m[j]==2: hd[i,j]-=lam/2
        ed,vd=eigh(hd); oned=np.where(m%2==1,4/m/np.sqrt(np.pi),0)
        for s in [1,2,4,8]:
            per=(F@(v@(np.exp(-s*e)*(v.T@one)))).real; dr=S@(vd@(np.exp(-s*ed)*(vd.T@oned)))
            hit=(per-dr).max(); bound=np.exp(-kap*np.tanh(kap*s)*lam+s*kap/2); worst=max(worst,hit/bound)
            w=per.max()/np.exp(-.5*np.log(np.cosh(kap*s))); worst=max(worst,w)
    rep('paths that touch the cut: E_x[touch; e^-int V] <= bound and E_x[e^-int V] <= cosh^-1/2 : largest ratio',worst<=1+1e-3,worst)
if PART=='item':
    # one plaquette term in the harmonic limit: norm of the difference against e*2 pi^2 s/M
    n=120; a=np.diag(np.sqrt(np.arange(1,n)),1); X2=(a+a.T)@(a+a.T)/2     # x^2 with lam x^2/2+p^2/(2lam) -> N+1/2 ; lam*x^2 = X2
    w=0
    for M in [200,2000]:
        for s in [2.5,5,8]:
            H0=np.diag(np.arange(n)+.5); H1=H0+4*X2/(2*M); e,v=eigh(H1); e=e
            D=(v*np.exp(-s*(e-.5)))@v.T-np.diag(np.exp(-s*np.arange(n)))
            R=M/(2*np.pi**2*s); 
            if R>1.01: w=max(w,np.linalg.norm(D[:80,:80],2)/(np.e/(R-1)))
    rep('one plaquette item: ||T_Y||/bound (harmonic limit)',w<1,w)
# one plaquette, physical space: charges n in Z^4 with sum 0, one transverse oscillator
def plaq(e2,U,J,h=0.,cut=2,nb=12,gauge=True):
    st=[c for c in itertools.product(range(-cut,cut+1),repeat=4) if sum(c)==0]; ix={c:i for i,c in enumerate(st)}
    Lp=np.array([[2,-1,0,-1],[-1,2,-1,0],[0,-1,2,-1],[-1,0,-1,2]],float); Li=np.linalg.pinv(Lp)
    N=len(st); d=np.array([U*sum(x*x for x in c)+(e2/2*np.dot(c,Li@np.array(c)) if gauge else 0) for c in st])
    if not gauge: nb=1
    om=2.; aa=np.diag(np.sqrt(np.arange(1,nb)),1) if nb>1 else np.zeros((1,1))
    q=np.sqrt(e2/(2*om))*(aa+aa.T)                      # coordinate (eta,A); H_T=e2 p^2/2+kappa^2 q^2/(2 e2), kappa=2
    eq,vq=eigh(q); W=(vq*np.exp(1j*(eq+h)/2))@vq.T.conj()
    Hop=np.zeros((N,N))
    for c,i in ix.items():
        for b in range(4):
            t=list(c); t[b]-=1; t[(b+1)%4]+=1; t=tuple(t)
            if t in ix: Hop[ix[t],i]+=1
    H=-J/2*np.kron(Hop,W); H=H+H.conj().T; H[np.diag_indices(N*nb)]+=(d[:,None]+om*(np.arange(nb)+(.5 if gauge else 0))[None]).ravel()
    return H,q,lambda g: J*np.vdot(g,(Hop@g.reshape(N,nb)@W.T).ravel()).real
if PART=='plaquette':
    cases=[(1,1,.1),(1,.2,.5),(.5,.0,.3),(3,.3,.5),(.3,.05,1.),(1,0,2.)]
    e2,U,J=cases[CASE]
    H,q,cosine=plaq(e2,U,J); e,v=eigh(H); del H; gap=e[1]-e[0]; g=v[:,0]; k2=4.
    qn=v.conj().T@(g.reshape(-1,len(q))@q.T).ravel(); chi=2*sum(abs(qn[1:])**2/(e[1:]-e[0])); Pi=k2/e2-k2**2*chi/e2**2; del v
    Jc=cosine(g)                                       # J sum_b <cos A_b>; eta_b^2=1/4
    h=.02; dE=(np.linalg.eigvalsh(plaq(e2,U,J,h)[0])[0]-e[0])*2/h**2
    Ue=U+e2/8                                          # largest eigenvalue of the Laplacian of the square is 4
    r0,r1=[np.linalg.eigvalsh(plaq(e2,Ue,J,x,3,1,False)[0])[0] for x in (0,h)]; Pr=(r1-r0)*2/h**2
    rep(f'one plaquette, e2={e2} U={U} J={J}: gap^2, kap^2+e2 J<cos>/4, e2/chi | Pi, E"(h), Pi_rot(U+e2/8)',gap**2<=e2/chi+1e-6 and e2/chi<=k2+e2*Jc/4+1e-6 and abs(dE-Pi)<2e-2*max(Pi,1e-3)+1e-4 and Pi<=Pr+1e-4,gap**2,k2+e2*Jc/4,e2/chi,Pi,dE,Pr)
if PART=='rotors':
    # rotor on one plaquette: E0(t) = const - (5/16) (J^4/U^3) cos(2t) + ..., 24 orders of the four hops; so Pi_rot/(kappa^2 U) = (5/16) (J/U)^4 + ...
    for j in [.05,.1]:
        h=.05; r0=eigh(plaq(1,1.,j,0,3,1,False)[0])[0][0]; r1=eigh(plaq(1,1.,j,h,3,1,False)[0])[0][0]; P=(r1-r0)*2/h**2
        rep(f'rotors on one plaquette, J/U={j}: Pi_rot/(kappa^2 U) divided by (J/U)^4, equal to 5/16 up to 0.01',abs(P/4/j**4-5/16)<.01,P/4/j**4)
mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6; bad+=(mb>600)
print('maxrss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); print('RESULT small_systems',PART,'PASS' if bad==0 else f'BAD {bad}'); raise SystemExit(0 if bad==0 else 1)
