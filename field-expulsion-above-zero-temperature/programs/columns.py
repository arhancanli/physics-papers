# The upper half of the argument (domination with random pair sources, Lemmas 2, 3, 4), EXACT, no letters, no cut: one time step, M = 1. Then a vertex is broken or carries two vectors
# S, S' with components +-1/2, a bond has the weight 1/2 + 1/2 cosh(beta lam (S_x.R(A)S_y + S'_x.R(A)S'_y)) (sum over the signs done), and the torus 2 x 2 x infinity is solved by its transfer matrix.
import numpy as np, resource, time
t0=time.time(); bad=0; rng=np.random.default_rng(3); lam=2.; kap=.5
def say(ok,t):
    global bad; bad+=(not ok); print(('PASS ' if ok else 'FAIL ')+t,flush=True)
phi=np.array([np.pi/4+np.pi/2*a for a in (0,1) for b in range(4)]); phj=np.array([np.pi/4+np.pi/2*b for a in (0,1) for b in range(4)])  # 8 classes of good states (two states each), number 9 = broken
SB=[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)]    # the eight bonds of the plane torus 2 x 2 (x -> x+e): sites 0=(0,0) 1=(1,0) 2=(0,1) 3=(1,1)
def kern(bl,A=0.):
    u=.5*np.cos(phi[:,None]-phi[None,:]+A)+.5*np.cos(phj[:,None]-phj[None,:]+A); k=np.ones((9,9)); k[:8,:8]=.5+.5*np.cosh(bl*u); return k
def top(beta,A,z,Y=(1,1,1,1),hop=None,vert=None,vert2=None):   # log of the largest eigenvalue; Y = weight of good vertices; vert2: other kernels in every second layer
    hop=[lam]*8 if hop is None else hop; D=np.ones((9,)*4)
    for l,(x,y) in enumerate(SB):
        k=kern(beta*hop[l],A[l]); k=k if x<y else k.T; sh=[1]*4; sh[x]=9; sh[y]=9; D=D*k.reshape(sh)
    for v in range(4): m=np.full(9,2.*Y[v]); m[8]=z; sh=[1]*4; sh[v]=9; D=D*m.reshape(sh)
    D=np.sqrt(D); ln=2*np.log(D.max()); D=D/D.max(); K0=kern(beta*lam); Ks=[[K0]*4 if vert is None else vert]; Ks.append(Ks[0] if vert2 is None else vert2); ln+=.5*sum(np.log(k.max()) for q in Ks for k in q); Ks=[[k/k.max() for k in q] for q in Ks]
    def ap(v,K):
        v=v*D
        for i in range(4): v=np.moveaxis(np.tensordot(K[i],v,(1,i)),0,i)
        return v*D
    v=D/np.linalg.norm(D); o=0
    for it in range(4000):
        u=ap(ap(v,Ks[0]),Ks[1]); n=np.vdot(v,u); v=u/np.linalg.norm(u)
        if abs(n/(o or 1)-1)<1e-14: break
        o=n
    assert np.isfinite(n) and n>0 and it<3999
    return ln+.5*np.log(n)
def lap(A,q=2):
    P=np.zeros((4,4),complex)
    for l,(x,y) in enumerate(SB): P[x,x]+=1; P[y,y]+=1; P[x,y]-=np.exp(1j*q*A[l]); P[y,x]-=np.exp(-1j*q*A[l])
    return P
ks=(np.arange(600)+.5)/600*np.pi
def ld(P,w,c,nk=ks):     # -log det(1-X) per unit length
    s=np.sqrt(w); X=c*s[None,:,None]*np.linalg.inv(P[None]+(2-2*np.cos(nk))[:,None,None]*np.eye(4)[None])*s[None,None,:]; e=np.linalg.eigvalsh(X); return (np.inf if e.max()>=1 else -np.log(1-e).sum(1).mean())
I0=lambda y:np.i0(2*np.sqrt(y))
def wmax(P,d): s=1/np.sqrt(d); return d*np.linalg.eigvalsh(s[:,None]*P*s[None,:])[0]
def flux(A): # the four faces, multiples of 2 pi in total
    g=lambda x,m:(x^1) if m==0 else (x^2); ix={(0,0):0,(1,0):1,(2,0):2,(3,0):3,(0,1):4,(2,1):5,(1,1):6,(3,1):7}
    return [A[ix[x,0]]+A[ix[g(x,0),1]]-A[ix[g(x,1),0]]-A[ix[x,1]] for x in range(4)]
twist=lambda a,b:np.array([a]*4+[b]*4)
unif=np.array([0,0,np.pi/2,np.pi/2,0,0,np.pi/2,np.pi/2]); unif=None
for _ in range(1):      # a field with flux 2 pi k, k = 1: every face pi/2 modulo 2 pi
    from itertools import product
    for c in product((0,np.pi/2,np.pi,-np.pi/2),repeat=8):
        if all(abs(np.exp(1j*b)-1j)<1e-9 for b in flux(c)): unif=np.array(c); break
print('     flux 1 field, faces mod 2 pi:',np.round(np.mod(flux(unif),2*np.pi),3))
mar=[];lhs=[];need=[];z1=[]
for beta in (.5,1.5,4.,12.):
    for z in (0.,3.):
        L0=top(beta,np.zeros(8),z); c=8/lam**2+4*beta*kap/lam
        for A,nm in ((twist(.15,0.),'t'),(twist(.5,.3),'t'),(unif,'u'),(rng.uniform(-.4,.4,8),'r'),(rng.uniform(-3,3,8),'r')):
            for U in (np.zeros(4),rng.uniform(0,.5,4)):
                P=lap(A)+np.diag(U); d=rng.uniform(.3,1,4) if U.any() else np.ones(4); W=np.clip(wmax(P,d),0,None)
                for rho in (.5,.97):
                    w=rho*W/c; l=top(beta,A,z,I0(w*beta**2/4))-L0; pay=(beta/2)**2/c*U.sum(); R=ld(P,w,c)+pay; mar.append(R-l); lhs.append(l-pay)
                    if not U.any() and W.min()>0:
                        lo,hi=0.,1.
                        for _ in range(30): m=(lo+hi)/2; lo,hi=(m,hi) if l>ld(P,w,m*c) else (lo,m)
                        need.append((hi,beta,z,nm,rho))
assert np.isfinite(mar).all() and np.isfinite(lhs).all()
say(min(mar)>=-1e-9,'domination with random sources, torus 2 x 2 x infinity, %d cases (beta lam = 1 to 24, fluxes 0 and 2 pi, broken vertices, Upsilon): smallest margin per length %.5f'%(len(mar),min(mar)))
n=sorted(need)[-3:]; print('     fraction of c_* that is really needed, three largest: '+', '.join('%.3f (beta=%g, z=%g, %s, rho=%g)'%x for x in n))
say(max(lhs)>1e-6,'control, must fail: determinant left out: left side up to %.4f > 0'%max(lhs))
A=twist(np.pi/2,0.); beta=12.; c=8/lam**2+4*beta*kap/lam; L0=top(beta,np.zeros(8),0.); P1=lap(A,1); w=.3*np.linalg.eigvalsh(P1)[0]*np.ones(4)/c; l=top(beta,A,0.,I0(w*beta**2/4))-L0
say(l>ld(P1,w,c)+1e-6,'control, must fail: Laplacian of charge 1 in the place of charge 2, twist by h/2e: %.4f against %.4f'%(l,ld(P1,w,c)))
# Lemma 4: marked bonds (every second vertical bond) at the sites of a set Mk: no Y there, hop 2 lam, price exp(2 kap beta lam)
m=[]
for beta in (.5,1.5,4.):
    c=8/lam**2+4*beta*kap/lam
    for Mk in ((0,),(0,3),(0,1,2)):
        A=rng.uniform(-.8,.8,8); P=lap(A); w=.9*np.clip(wmax(P,np.ones(4)),0,None)/c; w2=w.copy(); w2[list(Mk)]=0; V2=[kern(2*beta*lam) if v in Mk else kern(beta*lam) for v in range(4)]
        m.append(top(beta,np.zeros(8),0.)+.5*len(Mk)*2*kap*beta*lam+ld(P,w,c)-top(beta,A,0.,I0(w2*beta**2/4),vert2=V2))
say(min(m)>=0,'Lemma 4 with marked bonds, %d cases: smallest margin %.4f'%(len(m),min(m)))
# Lemma 3(a), used in Lemma 9: unequal hops, any field: log Z(A,hops) <= mean over v of log Z(uniform system with the hops of v)
m=[];q=[]
for beta in (1.,3.):
    for _ in range(6):
        h=lam*rng.uniform(.4,1,8); A=rng.uniform(-.5,.5,8)*rng.integers(0,2); un=[]
        for v in range(4):
            out=[l for l,(x,y) in enumerate(SB) if x==v]; inn=[l for l,(x,y) in enumerate(SB) if y==v]; e1=[h[l] for l in out if l<4]+[h[l] for l in inn if l<4]; e2=[h[l] for l in out if l>=4]+[h[l] for l in inn if l>=4]
            H=np.array([e1[0] if SB[l][0]<SB[l][1] else e1[1] for l in range(4)]+[e2[0] if SB[l][0]<SB[l][1] else e2[1] for l in range(4,8)]); un.append(top(beta,np.zeros(8),3.,hop=H))
        x=top(beta,A,3.,hop=h); m.append(np.mean(un)-x); q.append(x-top(beta,np.zeros(8),3.,hop=[h.mean()]*8))
say(min(m)>=-1e-10,'unequal hops, %d cases: smallest margin %.5f'%(len(m),min(m))); say(max(q)>1e-5,'control, must fail: the mean hop in the place of the mean of the logarithms: %.5f > 0'%max(q))
print('RESULT: '+('all passed' if not bad else 'FAILED'),' peak MB %.0f, %.0f s'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,time.time()-t0))
