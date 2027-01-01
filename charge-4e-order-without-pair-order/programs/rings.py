# Exact diagonalisation of rings of 3 to 6 pair islands, written from the statement of the theorems only.
# H = sum U(n-q)^2 + D[n odd] - sum_links J cos 2(t_x-t_y) + K cos(t_x-t_y); twist a on one link (a=pi is h/4e).
# usage: rings.py SEED CASES.  Every violated inequality is counted; the controls at the end must be violated.
import sys, resource, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from collections import defaultdict
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if sys.platform!='darwin': m*=1024
    if m>280: sys.exit('memory limit %.0f'%m)
    return m
class Ring:
    def __init__(s,L,w):                       # w charge values per island, centred on an even number near the offset
        s.L,s.w=L,w; c=np.arange(w**L); s.dig=np.stack([(c//w**x)%w for x in range(L)]).astype(np.int8); s.sec=s.dig.sum(0)
    def sector(s,S,base,q,U,D,J,K,twists):     # all matrices of the sector sum(dig)=S, one per twist
        idx=np.flatnonzero(s.sec==S); d=s.dig[:,idx].astype(float); n=d+base[:,None]
        diag=(U*(n-q[:,None])**2+D*(np.abs(n)%2)).sum(0); dim=len(idx); hop=[]
        for x in range(s.L):
            y=(x+1)%s.L
            for st,A in((1,K[x]),(2,J[x])):
                ok=(d[x]+st<s.w)&(d[y]-st>=0); t=idx[ok]+st*(s.w**x)-st*(s.w**y)
                hop.append((x==s.L-1,st,A,np.searchsorted(idx,t),np.flatnonzero(ok)))
        del d,n; out=[]; hop=[h for h in hop if h[2]!=0]; rr=np.concatenate([h[3] for h in hop]+[np.arange(0)]).astype(np.int32); cc=np.concatenate([h[4] for h in hop]+[np.arange(0)]).astype(np.int32)
        for a in twists:
            v=[np.full(len(i),-A/2*(np.exp(1j*a*st) if last else 1.)) for last,st,A,i,j in hop]; v=np.concatenate(v+[np.zeros(0)]); v=v if a%np.pi else np.real(v)
            T=sp.csr_matrix((v,(rr,cc)),shape=(dim,dim)); out.append((T+T.conj().T+sp.diags(diag)).tocsr())
        return idx,out
    def corr(s,idx,rho_vecs,wts,x,y,st):       # <exp(i st t_x) exp(-i st t_y)>
        d=s.dig[:,idx]; ok=(d[x]+st<s.w)&(d[y]-st>=0) if x!=y else None
        t=idx[ok]+st*(s.w**x)-st*(s.w**y); i=np.searchsorted(idx,t); j=np.flatnonzero(ok)
        return (wts*(np.conj(rho_vecs[i])*rho_vecs[j]).sum(0)).sum()
def low(M):
    if M.shape[0]<400: e,v=np.linalg.eigh(M.toarray()); return e[0],v[:,:1]
    e,v=eigsh(M,k=1,which='SA',tol=1e-11); return e[0],v
def base_for(q,w): return (2*np.round(q/2)).astype(int)-w//2        # window symmetric about an even number
def ising(L,K,D,T,anti=False):                 # -K sum s s - (D/2) sum s^x; T=0: ground state
    N=2**L; c=np.arange(N); s=np.stack([1-2*((c>>x)&1) for x in range(L)]); e=np.zeros(N)
    for x in range(L): e-=K[x]*s[x]*s[(x+1)%L]*(-1 if anti and x==L-1 else 1)
    M=np.diag(e)
    for x in range(L): M[c,c^(1<<x)]-=D/2
    E,V=np.linalg.eigh(M); p=np.exp(-(E-E[0])/T) if T else (E-E[0]<1e-9)*1.; Z=p.sum(); p/=Z
    C=[[float((p*(s[x]*s[y]*(V**2).T).sum(1)).sum()) for y in range(L)] for x in range(L)]
    return (E[0]-T*np.log(Z) if T else E[0]),np.array(C)
cnt=defaultdict(lambda:[0,0,9e9]); WID=[0]; PK={}
def chk(name,big,small,tol=1e-7):
    c=cnt[name]; c[0]+=1; c[2]=min(c[2],big-small); c[1]+=big<small-tol
def ground(R,base,q,U,D,J,K,a,around=5,centre=None):       # lowest energies of all sectors near the offset
    S0=int(round((q-base).sum())) if centre is None else centre-int(base.sum()); return {S+int(base.sum()):(S,)+low(R.sector(S,base,q,U,D,J,K,[a])[1][0]) for S in range(S0-around,S0+around+1)}
def zero_T(L,w,rng,kind):
    U=rng.uniform(.8,2); J=rng.uniform(.3,2 if L<6 else 1,L); q={'zero':np.zeros(L),'any':rng.uniform(-1,1,L),'uniform':np.full(L,rng.uniform(-1,1))}[kind]
    K=np.full(L,rng.uniform(.02,.5)); D=U+rng.uniform(1.05,6)*4*K[0]; m=D-U; x=4*K[0]/m
    R=Ring(L,w); base=base_for(q,w); A=np.zeros((L,L))
    for i in range(L): A[i,(i+1)%L]+=1; A[(i+1)%L,i]+=1
    e,v=np.linalg.eigh(np.eye(L)-2*K[0]/m*A); B=(v/np.sqrt(e))@v.T; kap=np.sqrt(m*(m-4*K[0]))
    G=ground(R,base,q,U,D,J,K,0.); N0=min(G,key=lambda n:G[n][1]); E0=G[N0][1]
    chk('Th2b even number',1,1+abs(N0%2)); chk('Th2b pair gap',min(G[N0+1][1],G[N0-1][1])-E0,kap)
    # rotor model of charge-two units: same ring, n even only, energy 4U k^2. If the inequality fails, the charge window is made wider once.
    rw=9 if L<6 else 7; r=Ring(L,rw); b=np.full(L,-(rw//2)); _,(M,)=r.sector(L*(rw//2),b,np.zeros(L),4*U,0.,np.zeros(L),J,[0.])
    ri=np.flatnonzero(r.sec==L*(rw//2)); rv=low(M)[1]; gr=[r.corr(ri,rv,1.,0,y,1).real for y in range(1,L//2+1)]
    for n in (N0,N0+1,N0-2):                   # every fixed number, not only the ground state
        idx=np.flatnonzero(R.sec==G[n][0]); g=[R.corr(idx,G[n][2],1.,0,y,2).real for y in range(1,L//2+1)]
        if min(np.subtract(g,gr))<-1e-7 and L<6:
            R2=Ring(L,w+4); b2=base_for(q,w+4); S=n-int(b2.sum()); i2,(M2,)=R2.sector(S,b2,q,U,D,J,K,[0.]); v2=low(M2)[1]; g=[R2.corr(i2,v2,1.,0,y,2).real for y in range(1,L//2+1)]; WID[0]+=1
        for u,v in zip(g,gr): chk('Th1 4e order, fixed number',u,v,1e-6 if L<6 else 1e-4)
    EE={}
    for a in ((0.,.4,1.1,np.pi/2,2.3) if L<6 else (0.,)):
        for sh in (0,np.pi):
            Ga=ground(R,base,q,U,D,J,K,a+sh,2,N0); na=min(Ga,key=lambda n:Ga[n][1]); EE[a,sh]=Ga[na][1]; idx=np.flatnonzero(R.sec==Ga[na][0])
            for y in range(1,L//2+1): chk('Th2a pair correlation, any twist',B[0,y],abs(R.corr(idx,Ga[na][2],1.,0,y,1)))
        b=.2027*(1-x)/(K[0]*x**(L-1))
        if b>1/U: chk('Th2c period h/4e, T=0',5*K[0]*x**(L-1)*((1.573+(J.max()+K[0])/U)*L+np.log(3))/(1-x),abs(EE[a,0]-EE[a,np.pi]))
    if kind=='zero':
        Ip,C=ising(L,K,D,0); Ia,_=ising(L,K,D,0,True); idx=np.flatnonzero(R.sec==G[N0][0])
        for y in range(1,L//2+1): chk('Th4a Ising bound, T=0',C[0,y],abs(R.corr(idx,G[N0][2],1.,0,y,1)))
        for a in ((0.,1.1) if L<6 else (0.,)): chk('Th4b Ising wall, T=0',Ia-Ip,abs(EE[a,0]-EE[a,np.pi]))
    PK[L]=max(PK.get(L,0),mem()); return
def warm(L,w,rng,kind,big=False):              # all levels; Theorems 1, 2, 4 at T>0
    U=rng.uniform(.8,2); J=rng.uniform(.3,2,L); q=np.zeros(L) if kind=='zero' else rng.uniform(-1,1,L); T=rng.uniform(.1,.8)
    K=np.full(L,rng.uniform(.02,.5)); D=U+rng.uniform(1.05,8)*4*K[0]; m=D-U; x=4*K[0]/m
    if kind=='zero' and rng.random()<.5: D=rng.uniform(0,1)
    R=Ring(L,w); base=base_for(q,w); tw=[0.,np.pi,.7,.7+np.pi]; Z=np.zeros(4); g=np.zeros((4,L),complex); g2=np.zeros(L); E00=None
    for S in range(L*(w-1)+1):
        idx,Ms=R.sector(S,base,q,U,D,J,K,tw)
        for k,M in enumerate(Ms):
            e,v=np.linalg.eigh(M.toarray()); p=np.exp(-e/T); Z[k]+=p.sum()
            for y in range(1,L): g[k,y]+=R.corr(idx,v,p,0,y,1)
            if k==0:
                for y in range(1,L): g2[y]+=R.corr(idx,v,p,0,y,2).real
    rw={3:11,4:9}[L]; r=Ring(L,rw); b=np.full(L,-(rw//2)); ZR=0; gr=np.zeros(L)
    for S in range((rw-1)*L+1):
        idx,(M,)=r.sector(S,b,np.zeros(L),4*U,0.,np.zeros(L),J,[0.]); e,v=np.linalg.eigh(M.toarray()); p=np.exp(-e/T); ZR+=p.sum()
        for y in range(1,L): gr[y]+=r.corr(idx,v,p,0,y,1).real
    for y in range(1,L):
        chk('Th1 4e order, T>0',g2[y]/Z[0],gr[y]/ZR,1e-6)
        if D>U+4*K[0]:
            for k in range(4): chk('Th2a pair correlation, T>0',2*x**min(y,L-y)/(1-x),abs(g[k,y])/Z[k])
    if D>U+4*K[0]:
        W=2*K[0]*x**(L-1)/(T*(1-x))
        if np.exp(W)<2:
            for i,j in((0,1),(2,3)): chk('Th2c period h/4e, T>0',np.log(np.exp(W)/(2-np.exp(W))),abs(np.log(Z[i]/Z[j])))
    if kind=='zero':
        Fp,C=ising(L,K,D,T); Fa,_=ising(L,K,D,T,True)
        for y in range(1,L): chk('Th4a Ising bound, T>0',C[0,y],abs(g[0,y])/Z[0])
        for i,j in((0,1),(2,3)): chk('Th4b Ising wall, T>0',Fa-Fp,T*abs(np.log(Z[i]/Z[j])))
    mem()
def pair_ring(L,w,rng):                        # J=0=D: single pairs only, random links, charging energies and offsets; E(flux) over one period
    U=np.full(L,rng.uniform(.4,2)); K=rng.uniform(.2,2,L); q=rng.uniform(-1,1,L); R=Ring(L,w); base=base_for(q,w); a=np.linspace(0,np.pi,13); E=[]
    for t in a: g=ground(R,base,q,U[0],0.,np.zeros(L),K,t,3); E.append(min(v[1] for v in g.values()))
    E=np.array(E); F=np.concatenate([E,E[-2:0:-1]]); c=np.abs(np.fft.rfft(F)); chk('Th7 quantum pair ring: one valley',np.diff(E).min(),0,1e-8); chk('Th7 quantum pair ring: A(h/2e)/A(h/4e)',c[1]/c[2],1.)
if __name__=='__main__':
    seed,cases=int(sys.argv[1]),int(sys.argv[2]); rng=np.random.default_rng(seed)
    for c in range(cases):
        for L,w in((3,13),(4,13),(5,9)):
            zero_T(L,w,rng,('zero','any','uniform')[c%3])
        for L,w in((3,13),(4,9)): warm(L,w,rng,('zero','any')[c%2])
        for L,w in((3,13),(4,9),(5,9)): pair_ring(L,w,rng)
        if c%4==0: zero_T(6,9,rng,('any','zero')[c%8>0])
    bad=0
    for k,(n,b,mn) in sorted(cnt.items()): print(f'{k:36s} tests {n:5d} violated {b}  smallest margin {mn:.2e}'); bad+=b
    # controls: outside the assumptions the conclusions must fail
    L,w=4,9; R=Ring(L,w); o=np.ones(L); q=np.full(L,1.); f=[]
    U,D,J,K=1.,1.,.1*o,.02*o; b=base_for(q,w); G=ground(R,b,q,U,D,J,K,0.); N=min(G,key=lambda n:G[n][1]); p=abs(R.corr(np.flatnonzero(R.sec==G[N][0]),G[N][2],1.,0,2,1)); xx=.08/D
    f.append(('offset 1, D=U: pair correlation above the bound written with m=D',p,xx**2/np.sqrt(1-xx)))
    _,C=ising(L,K,D,0); f.append(('offset 1, D=U: pair correlation above the Ising bound',p,C[0,2]))
    q=np.full(L,.5); U,D,K=1.,1.5,2.*o; b=base_for(q,w); G=ground(R,b,q,U,D,J,K,0.); N=min(G,key=lambda n:G[n][1]); Gp=ground(R,b,q,U,D,J,K,np.pi)
    mn=lambda g:min(t[1] for t in g.values()); H=ground(R,b,q,U,D,J,K,np.pi/2)
    f.append(('K large: change of E at h/4e above the barrier at h/8e',abs(mn(Gp)-mn(G)),abs(mn(H)-mn(G))))
    odd=[]
    for qq in np.linspace(0,1,11):
        g=ground(R,base_for(np.full(L,qq),w),np.full(L,qq),U,D,J,K,0.); odd.append(min(g,key=lambda n:g[n][1])%2)
    f.append(('K large: ground states with an odd number of pairs, out of 11',sum(odd),.5))
    print('example U=1 J=1.5 D=3 K=.1, offsets drawn from [-1,1]: |pair correlation| and 4e correlation at the largest distance, energy at h/4e and at h/8e minus energy at 0')
    rg=np.random.default_rng(7); qq=rg.uniform(-1,1,6)
    for L,w in((3,13),(4,9),(5,9),(6,9)):
        R=Ring(L,w); o=np.ones(L); q=qq[:L]; b=base_for(q,w); g=ground(R,b,q,1.,3.,1.5*o,.1*o,0.,2); N=min(g,key=lambda n:g[n][1]); ix=np.flatnonzero(R.sec==g[N][0]); e=[g[N][1]]+[low(R.sector(g[N][0],b,q,1.,3.,1.5*o,.1*o,[t])[1][0])[0] for t in(np.pi,np.pi/2)]; y=L//2
        print('   L=%d pairs N=%d  distance %d: pair %.2e, 4e %.4f;  E(h/4e)-E(0) %.2e  E(h/8e)-E(0) %.2e; x=%.2f'%(L,N,y,abs(R.corr(ix,g[N][2],1.,0,y,1)),R.corr(ix,g[N][2],1.,0,y,2).real,e[1]-e[0],e[2]-e[0],.4/2)); mem()
    for n,u,v in f: print(f'control {n}: {u:.4f} > {v:.4f}', 'fails as it must' if u>v else 'CONTROL DID NOT FAIL'); bad+=not u>v
    print('peak after each size',{k:round(v) for k,v in PK.items()}); print('states recomputed with a wider charge window',WID[0]); print('seed',seed,'violations or dead controls',bad,'peak MB %.0f'%mem()); sys.exit(int(bad>0))
