# Exchange of fluxes as a parallel transport of the zero modes of the matter fermions, for both orientations; hops as in the spin model (bond off, field and trap, bond on).
import numpy as np, itertools, sys
from common import *
import common
def low(A,q):
    w,V=np.linalg.eigh(A.T@A); return V[:,:q],np.sqrt(max(w[q],0)),np.sqrt(max(w[q-1],0))
class Run:
    def __init__(s,Lx,Ly,flux,o=1,m=1.):
        s.lat=Lat(Lx,Ly); s.o=o*np.ones((Lx,Ly)); s.ux=np.ones((Lx,Ly)); s.uy=np.ones((Lx,Ly)); s.ux[-1]*=-1; s.uy[:,-1]*=-1; s.q=len(flux); s.m=m
        for a,b in zip(flux[::2],flux[1::2]):
            # string from a to b: first vertical (x-bonds), then horizontal (y-bonds)
            x,y=a
            while y!=b[1]: 
                t=1 if b[1]>y else -1; s.ux[x,max(y,y+t)%Ly]*=-1; y+=t
            s.lat.string(s.uy,min(x,b[0]),max(x,b[0]),y)
        W=s.lat.W(s.ux,s.uy); assert {tuple(z) for z in np.argwhere(W<0)}=={tuple(f) for f in flux},np.argwhere(W<0)
        V,g,l=low(s.A(),s.q); s.gap=g; s.lev=l; s.flux=[tuple(f) for f in flux]
        # one localised real zero mode for each flux
        F=np.zeros((2*s.lat.N,s.q))
        for j,(x,y) in enumerate(flux):
            dx=abs((s.lat.X-x+Lx//2)%Lx-Lx//2); dy=abs((s.lat.Y-y+Ly//2)%Ly-Ly//2); w=np.repeat((np.maximum(dx,dy).ravel()<=2)*1.,2)
            e,c=np.linalg.eigh(V.T@(w[:,None]*V)); F[:,j]=V@c[:,-1]
        U,_,T=np.linalg.svd(F,full_matrices=False); s.F0=U@T
    def A(s,ext=None): return s.lat.A(s.ux,s.uy,s.o,m=s.m,ext=ext)
    def step(s,F,A):
        V,g,l=low(A,s.q); s.gap=min(s.gap,g); s.lev=max(s.lev,l); U,_,T=np.linalg.svd(V.T@F); return V@(U@T)
    def hop(s,F,p,d,n=8,spin=True):
        """flux p moves by the unit vector d; returns new frame and place"""
        Lx,Ly=s.lat.Lx,s.lat.Ly; x,y=p
        if d[1]: arr,b=s.ux,(x,(y+1)%Ly if d[1]>0 else y); kind='e' if s.o[0,0]>0 else 'f'      # x-bond, left end: i b e or i b f
        else: arr,b=s.uy,((x+1)%Lx if d[0]>0 else x,y); kind='d'
        u=arr[b]; q=((x+d[0])%Lx,(y+d[1])%Ly)
        if not spin:
            for t in np.linspace(0,1,2*n+1)[1:]: arr[b]=u*(1-2*t); F=s.step(F,s.A())
            arr[b]=-u; return F,q
        for t in np.linspace(0,1,n+1)[1:]: arr[b]=u*(1-t); F=s.step(F,s.A())
        F=np.vstack([F,np.zeros((2,s.q))])      # stage II: eps = (1/2) cos(th) w, W_p = (i b b') w; with the old sign u the flux is at p, W_p = -1, so w = -u
        for th in np.linspace(0,np.pi,2*n+1)[1:]: F=s.step(F,s.A(ext=(-.5*np.cos(th)*u,np.sin(th),int(s.lat.r[b]),kind)))
        assert abs(F[-2:]).max()<1e-9; F=F[:-2]
        for t in np.linspace(0,1,n+1)[1:]: arr[b]=-u*t; F=s.step(F,s.A())
        return F,q
    def route(s,F,p,path,**k):
        s.nh={}; 
        for d in path: F,p=s.hop(F,p,d,**k)
        return F,p
    def gauge(s,u0):
        ux0,uy0=u0; Lx,Ly=s.lat.Lx,s.lat.Ly; g=np.zeros((Lx,Ly)); g[0,0]=1; st=[(0,0)]; a=s.ux*ux0; c=s.uy*uy0
        while st:
            x,y=st.pop()
            for (X,Y,z) in (((x+1)%Lx,y,a[x,y]),((x-1)%Lx,y,a[(x-1)%Lx,y]),(x,(y+1)%Ly,c[x,y]),(x,(y-1)%Ly,c[x,(y-1)%Ly])):
                if g[X,Y]==0: g[X,Y]=g[x,y]*z; st.append((X,Y))
        assert np.all(a==g*np.roll(g,-1,0)) and np.all(c==g*np.roll(g,-1,1)); 
        return g if g.sum()>0 else -g
    def close(s,F,u0):
        g=s.gauge(u0); R=s.F0.T@(np.repeat(g.ravel(),2)[:,None]*F); s.ux,s.uy=u0; return R
def R4(k,d): return [(0,1)]*d if k=='U' else [(0,-1)]*d if k=='D' else [(1,0)]*d if k=='R' else [(-1,0)]*d
def exchange(r,i,k,d,rev=False,**kw):
    """fluxes number i (left) and k (right), distance d on a row; i goes up, k goes left, i goes right and down; rev: the reversed path"""
    u0=(r.ux.copy(),r.uy.copy()); F=r.F0.copy(); pi,pk=r.flux[i],r.flux[k]
    if not rev:
        F,p=r.route(F,pi,R4('U',d),**kw); F,_=r.route(F,pk,R4('L',d),**kw); F,_=r.route(F,p,R4('R',d)+R4('D',d),**kw)
    else:   # the same curves backwards
        F,p=r.route(F,pk,R4('U',d)+R4('L',d),**kw); F,_=r.route(F,pi,R4('R',d),**kw); F,_=r.route(F,p,R4('D',d),**kw)
    return r.close(F,u0)
def perm(R,tol): S=np.round(R); return S,abs(R-S).max()
def spinrep(S):
    """operator on 2^n states that turns g_j into sum_k S_kj g_k, for a signed permutation S of determinant 1, by products of reflections; normalised"""
    n=len(S)//2; X=np.array([[0,1],[1,0]],complex); Yy=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1]).astype(complex); g=[]
    for a in range(n):
        for M in (X,Yy):
            t=np.eye(1)
            for b in range(n): t=np.kron(t,Z if b<a else M if b==a else np.eye(2))
            g.append(t)
    O=S.copy(); B=np.eye(2**n,dtype=complex)
    for j in range(2*n):       # O = (reflections): successively fix the unit vectors
        v=O[:,j]-np.eye(2*n)[:,j]
        if np.linalg.norm(v)<1e-9: continue
        v/=np.linalg.norm(v); O=O-2*np.outer(v,v@O); B=B@sum(v[a]*g[a] for a in range(2*n))
    for j in range(2*n): assert np.allclose(B@g[j]@B.conj().T*(1 if round(np.linalg.det(S))>0 else -1),sum(S[a,j]*g[a] for a in range(2*n)))
    par=np.eye(2**n,dtype=complex)
    for a in g: par=par@a
    par*=1j**n; par=par if np.allclose(par@par,np.eye(2**n)) else None
    return B,par
def noncomm(S,T):
    """min over phases of |BB' - e^{i th} B'B| on the states of one parity, the larger of the two parities"""
    B,par=spinrep(S); C,_=spinrep(T); out=[]
    e,V=np.linalg.eigh(par)
    for s in (1,-1):
        Q=V[:,abs(e-s)<1e-9]; b=Q.conj().T@B@Q; c=Q.conj().T@C@Q; ph=np.angle(np.linalg.eigvals(np.linalg.inv(c@b)@(b@c)))
        ph=np.sort(ph%(2*np.pi)); gaps=np.diff(np.append(ph,ph[0]+2*np.pi)); w=2*np.pi-gaps.max(); out.append(2*np.sin(min(w,2*np.pi)/4))
    return max(out)
part=sys.argv[1]
if part=='two':
    d=6; res={}
    for o in (1,-1):
        r=Run(16,16,[(3,4),(9,4)],o); A=r.A(); pf=pfsign(A+.05*(np.outer(r.F0[:,0],r.F0[:,1])-np.outer(r.F0[:,1],r.F0[:,0])))
        for name,kw in (('hops of the spin model',dict(n=5)),('bond signs changed linearly',dict(n=5,spin=False)),('reversed path',dict(n=5,rev=True))):
            R=exchange(r,0,1,d,**kw); S,e=perm(R,.1); res[o,name]=(S[1,0],S[1,0]*pf)
            check('orientation %+d, %s: mode 1 -> %+d mode 2, mode 2 -> %+d mode 1'%(o,name,S[1,0],S[0,1]),e<.05 and S[1,0]*S[0,1]==-1,'error %.1e, gap %.2f, levels below %.1e'%(e,r.gap,r.lev))
    for name in ('hops of the spin model','reversed path'):
        check('sense of the rotation against the fermion parity flips with the orientation, %s'%name,res[1,name][1]==-res[-1,name][1],'%+d and %+d'%(res[1,name][1],res[-1,name][1]))
    check('and it flips when the path is reversed',res[1,'reversed path'][1]==-res[1,'hops of the spin model'][1])
    r=Run(16,16,[(3,4),(9,4)],1); u0=(r.ux.copy(),r.uy.copy())
    F,_=r.route(r.F0.copy(),(3,4),R4('U',4)+R4('L',2)+R4('D',4)+R4('R',2),n=4); S,e=perm(r.close(F,u0),.1); check('control: a closed path around nothing does nothing',e<.05 and np.allclose(S,np.eye(2)),'error %.1e'%e)
    r=Run(20,20,[(3,3),(9,9)],1); u0=(r.ux.copy(),r.uy.copy())
    F,_=r.route(r.F0.copy(),(3,3),R4('R',12)+R4('U',12)+R4('L',12)+R4('D',12),n=2,spin=False); S,e=perm(r.close(F,u0),.1); check('a full turn around the other flux reverses both modes',e<.1 and np.allclose(S,-np.eye(2)),'error %.1e'%e)
    for d2 in (1,2,3,4,5,6):
        r=Run(16,16,[(3,4),(3+d2,4)],1); R=exchange(r,0,1,d2,n=5); S,e=perm(R,.1); print('  distance %d: error of the signed permutation %.1e, smallest gap on the path %.3f, splitting %.1e'%(d2,e,r.gap,r.lev)); last=(d2,e,r.gap)
        if d2==1: check('control: at distance 1 the statement fails (splitting of order 1)',r.lev>.1,'splitting %.2f'%r.lev)
else:
    o=1 if part=='plus' else -1; d=6; fl=[(3,4),(9,4),(15,4),(21,12)]
    r=Run(24,16,fl,o); S1,e1=perm(exchange(r,0,1,d,n=3),.1); S2_,e2=perm(exchange(r,1,2,d,n=3),.1)
    check('orientation %+d: two neighbouring exchanges of four fluxes are signed permutations of determinant 1'%o,max(e1,e2)<.1 and round(np.linalg.det(S1))==1==round(np.linalg.det(S2_)),'errors %.1e %.1e, gap %.2f, splitting %.1e'%(e1,e2,r.gap,r.lev))
    check('the other modes do not change',np.allclose(S1[2:,2:],np.eye(2)) and S2_[0,0]==1 and S2_[3,3]==1)
    check('order of two exchanges: distance from commuting up to a phase is 1',abs(noncomm(S1,S2_)-1)<1e-9,'%.6f'%noncomm(S1,S2_))
    check('control: two exchanges of the same pair commute',noncomm(S1,S1)<1e-9)
    check('control: exchanges of disjoint pairs commute',noncomm(S1,np.round(np.block([[np.eye(2),np.zeros((2,2))],[np.zeros((2,2)),np.array([[0,-1],[1,0]])]])))<1e-9)
    check('control: two full turns commute up to a phase, as in an Abelian phase',noncomm(S1@S1,S2_@S2_)<1e-9)
    T=np.array([[0,-1.],[1,0]]); check('control: with two fluxes only, every exchange is a phase',noncomm(T,T.T)<1e-9 and np.allclose(abs(spinrep(T)[0]),np.eye(2)))
done()
