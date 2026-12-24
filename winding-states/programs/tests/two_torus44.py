# d=2, a quantum torus: 4 x 4 rotors, charges cut at |n|<=1, neutral sector (5196627 states). Slab B = 2 layers (8 sites).
# Lemma 4.1: lowest eigenvalue of H + c|a_B|^2 against E + c - J Gam t mu beta, c = J Gam t mu (1-t/2)/(1+mu); and the limit t,mu->0: <1-|a_B|^2> <= beta.
import numpy as np, scipy.sparse as sp, itertools, sys, time, resource
st=np.array(list(itertools.product((-1,0,1),repeat=8)),dtype=np.int8); q=st.sum(1); pw=3**np.arange(7,-1,-1); code=((st+1)@pw).astype(int)
idx={c:np.where(q==c)[0] for c in range(-8,9)}; pos=np.zeros(6561,int)
for c in idx: pos[idx[c]]=np.arange(len(idx[c]))
site=lambda r,c:4*(r%2)+c%4            # rows 0,1 = upper half (the slab), rows 2,3 = lower half
def up(x,c):                            # u_x : charge c -> c+1 inside one half
    s=idx[c][st[idx[c],x]<1]; return sp.csr_matrix((np.ones(len(s),np.float32),(pos[s+pw[x]],pos[s])),shape=(len(idx[c+1]) if c<8 else 1,len(idx[c])))
UP={(x,c):up(x,c) for x in range(8) for c in range(-8,8)}
def pair(x,y,c): return UP[x,c-1]@UP[y,c-1].T if c>-8 else sp.csr_matrix((1,1))   # u_x conj(u_y) at charge c
nn=[(site(r,c),site(r,c+1)) for r in (0,1) for c in range(4)]+[(site(0,c),site(1,c)) for c in range(4)]
def half(U,J,c2):
    out={}
    for c in range(-8,9):
        A=sp.diags(U/2*(st[idx[c]].astype(float)**2).sum(1)).tocsr()
        for x,y in nn: P=pair(x,y,c); A=A-J/2*(P+P.T)
        if c2:
            for x in range(8):
                for y in range(8):
                    if x!=y: A=A+c2/64*pair(x,y,c)
            A=A+c2/8*sp.identity(len(idx[c]))
        out[c]=A.tocsr().astype(np.float32)
    return out
cross=[(site(1,c),site(0,c)) for c in range(4)]+[(site(0,c),site(1,c)) for c in range(4)]   # rows 1-2 and 0-3 (periodic), (upper site, lower site)
sizes={c:(len(idx[c]),len(idx[-c])) for c in range(-8,9)}
def mv(X,HA,HB,J):
    Y={c:HA[c]@X[c]+(HB[-c]@X[c].T).T for c in X}
    for x,y in cross:
        for c in range(-8,8):            # upper charge c -> c+1, lower -c -> -c-1
            Z=(UP[y,-c-1].T@X[c].T).T; Y[c+1]-=np.float32(J/2)*(UP[x,c]@Z); Z=(UP[y,-c-1]@X[c+1].T).T; Y[c]-=np.float32(J/2)*(UP[x,c].T@Z)
    return Y
dot=lambda A,B:sum(float(np.vdot(A[c],B[c])) for c in A)
def lanczos(HA,HB,J,n,vec=False,x0=None):
    X={c:np.exp(-.6*((st[idx[c]]**2).sum(1)[:,None]+(st[idx[-c]]**2).sum(1)[None,:])).astype(np.float32) for c in sizes} if x0 is None else x0
    def go(coef):
        a=[];b=[];nx=dot(X,X)**-.5; V={c:np.float32(nx)*X[c] for c in X}; W=None; S=None
        for k in range(n):
            if coef is not None: S={c:np.float32(coef[k])*V[c] for c in V} if S is None else {c:S[c]+np.float32(coef[k])*V[c] for c in V}
            Y=mv(V,HA,HB,J); al=dot(V,Y); a.append(al)
            for c in Y:
                Y[c]-=np.float32(al)*V[c]
                if W is not None: Y[c]-=np.float32(b[-1])*W[c]
            be=dot(Y,Y)**.5; b.append(be); W=V; V=Y; [np.multiply(V[c],np.float32(1/be),out=V[c]) for c in V]; Y=None
        return a,b,S
    a,b,_=go(None); T=np.diag(a)+np.diag(b[:-1],1)+np.diag(b[:-1],-1); e,w=np.linalg.eigh(T); r=b[-1]*abs(w[-1,0])
    return (e[0],r,go(w[:,0])[2]) if vec else (e[0],r,None)
p=2*np.pi*np.arange(4)/4; ep=(4-2*np.cos(p)[:,None]-2*np.cos(p)[None,:]).ravel(); I=(np.sort(ep)[1:]**-.5).sum()/16; Gam=16.; ok=True; J=1.
ctl=9
for U in (2.,6.):
    t0=time.time(); HB=half(U,J,0); E,r1,psi=lanczos(HB,HB,J,26,True); nr=dot(psi,psi)
    a2=1/8+sum(float(np.vdot(psi[c],sum(pair(x,y,c) for x in range(8) for y in range(8) if x!=y)@psi[c])) for c in psi)/nr/64
    occ=sum(float((psi[c]**2*((st[idx[c]]**2).sum(1)[:,None]+(st[idx[-c]]**2).sum(1)[None,:])).sum()) for c in psi)/nr/16
    be=(U/2)**.5*I; y=.75; line=[]
    t=.5; mu=max(.1,(y/be)**.5-1) ; c2=Gam*t*mu*(1-t/2)/(1+mu); L1,r2,_=lanczos(half(U,J,c2),HB,J,26,False,psi); slack=L1-E-(c2-Gam*t*mu*be); half_cost=L1-E-(c2-Gam*t*mu*be/2)
    good=1-a2<=be and slack>=-1e-3; ok&=good; ctl=min(ctl,half_cost)
    print('U/J=%g E=%.5f (residual %.0e) mean n^2=%.3f | <1-|a_B|^2>=%.4f <= beta=%.4f | t=%.1f mu=%.2f: slack %.4f (residual %.0e), with half the cost %.4f | %.0f s'%(U,E,r1,occ,1-a2,be,t,mu,slack,r2,half_cost,time.time()-t0),flush=True)
print('RESULT','PASS' if ok and ctl<0 else 'CHECK','memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
