# Letters on the vertical bonds. (a) one bond, two windows, unbounded letters: inequality of Lemma 5: exp(wQ) <= K_b + C w^2 2^N in all sectors; (b) plane of two sites with two bonds (flux between them), all signs, two groups,
# two time steps, the true pair functional: lower half (Golden-Thompson, Gibbs along the third direction); (c) 3 x 3 plane torus, two time steps, letters cut with an error bound: K_z real and symmetric, trace inequality.
import numpy as np, itertools, resource, time, sys
from math import sqrt, factorial as fac, log
t0=time.time(); bad=0; rng=np.random.default_rng(7)
def say(ok,t):
    global bad; bad+=(not ok); print(('PASS ' if ok else 'FAIL ')+t,flush=True)
# (a) normal modes of s^f: |s^1|^2 = 2 b b', |s^2|^2 = 2 d d'; B_i = 4 b b' d d'. Sector: differences (D1,D2) of the numbers of b,b' and d,d' in each window; p,q = smaller numbers.
def onebond(w,lam,pm,dif,Jpos,c3=None,ker=False):
    st=list(itertools.product(range(pm),repeat=4)); ix={s:i for i,s in enumerate(st)}; n=len(st); N=np.array([2*sum(s)+sum(dif) for s in st])
    v=np.where((N==0)&(not Jpos),1.,.5*lam**N.astype(float)); one=[]
    for win in (0,1):
        B=np.zeros((n,n)); D1,D2=dif[2*win:2*win+2]
        for s,i in ix.items():
            t=list(s); p,q=t[2*win],t[2*win+1]
            if p and q: t[2*win]-=1; t[2*win+1]-=1; B[ix[tuple(t)],i]=4*sqrt(p*(p+D1)*q*(q+D2))
        one.append(B)
    Y=np.eye(n)
    for B in one:
        S=np.eye(n); P=np.eye(n)
        for k in range(1,pm): P=P@B*w/k**2; S=S+P
        Y=S@Y
    sv=np.sqrt(v); Yt=sv[:,None]*Y/sv[None,:]; Bt=sv[:,None]*(one[0]+one[1])/sv[None,:]; cut=(N<=w**-.25)*1.; Qm=cut[:,None]*(Bt+Bt.T)*cut[None,:]
    e,V=np.linalg.eigh(w*Qm); assert abs(e).max()<=1; D=Yt.T@Yt-(V*np.exp(e))@V.T; g=2.**(-N/2.) if not ker else np.ones(n); return np.linalg.eigvalsh(g[:,None]*D*g[None,:])[0]/w**2
r=[];rc=[]
for dif,J in (((0,0,0,0),0),((0,0,0,0),1),((1,0,0,0),1),((1,1,0,2),0),((2,0,1,1),1)):
    r.append([onebond(w,1.,pm,dif,J) for w,pm in ((1e-3,4),(1e-3,5),(1e-4,5),(1e-5,5),(2e-6,5))])
say(all(min(x)>-1000 and abs(x[1]-x[0])<.02*abs(x[1])+.5 for x in r),'inequality of Lemma 5, one bond, two windows, five sectors: smallest eigenvalue/w^2 (w=1e-3 with two cuts, 1e-4, 1e-5, 2e-6; must stay bounded): '+' | '.join(' '.join('%.0f'%y for y in x) for x in r))
rc=[onebond(1e-3,1.,pm,(0,0,0,0),0,ker=True) for pm in (3,4,5)]; say(rc[2]<1.5*rc[1]<2*rc[0],'control, must run away: without the weight 2^N: '+' '.join('%.0f'%x for x in rc))
# (b)
s1=np.array([[0,1],[1,0.]]); s2=np.array([[0,-1j],[1j,0]]); I2=np.eye(2); pr=lambda s,c:np.kron(s if c&2 else I2,s if c&1 else I2)
def two_site(beta,lam,A,K=0.):
    modes=[(f,a,k) for f in (0,1) for k in (0,1) for a in (0,1)]; bw=[m for m in itertools.product(range(5),repeat=8) if sum(m) in (0,2,4)]; nb=np.array([sum(m) for m in bw]); d=beta/2
    st=np.array([(i,j) for i in range(len(bw)) for j in range(len(bw)) if nb[i]+nb[j]<=4]); v=np.where(nb==0,1.,.5*lam**nb); rb=np.array([(sqrt(d)/2)**sum(m)/sqrt(np.prod([float(fac(x)) for x in m])) for m in bw])
    code=np.array([[sum((m[4*f+t]%2)*4**(3-t) for t in range(4)) for f in (0,1)] for m in bw])
    tab=0
    for c in itertools.product((0,1,-1),repeat=2):
        p=np.prod([.5 if x==0 else .25 for x in c]); h=sum(c[i]*np.exp(1j*A[i]) for i in (0,1)); sp=np.array([[0,1.],[0,0]]); m=h*np.kron(sp,sp.T); H=-lam/2*(m+m.conj().T)
        e,V=np.linalg.eigh(H); U=(V*np.exp(-beta/4*e))@V.conj().T; g=np.zeros(256,complex)
        for x in itertools.product(range(4),repeat=4): g[x[0]*64+x[1]*16+x[2]*4+x[3]]=np.trace(U@pr(s1,x[0])@U@pr(s2,x[1])@U@pr(s1,x[2])@U@pr(s2,x[3]))
        tab=tab+p*np.outer(g,g)
    cf=[2*code[st[:,0],f]+code[st[:,1],f] for f in (0,1)]; im=abs(tab.imag).max()/abs(tab).max(); tab=tab.real
    q=rb[st[:,0]]*rb[st[:,1]]*np.sqrt(v[st[:,0]]*v[st[:,1]]); par=np.array([sum(m[:4])%2 for m in bw]); cl=par[st[:,0]]^par[st[:,1]]; T=[]; off=0.
    for k in sorted(set(cl)):      # T does not connect words with different parities of the number of letters of group 1 (rotation by pi about the third axis): blocks
        i=np.where(cl==k)[0]; T.append(tab[cf[0][i][:,None]^cf[0][i][None,:],cf[1][i][:,None]^cf[1][i][None,:]]*q[i][:,None]*q[i][None,:])
        if k: off=max(off,abs(tab[cf[0][i[0]]^cf[0][cl==0],cf[1][i[0]]^cf[1][cl==0]]).max())
    assert off<1e-12*abs(tab).max(); st=(st,np.where(cl==0)[0])
    low=np.zeros(len(bw))         # B maps the words of length 4 to the empty word: row vector <0|B
    ix={m:i for i,m in enumerate(bw)}
    for a,b in itertools.product((0,1),repeat=2):
        for k,k2,l,l2 in itertools.product((0,1),repeat=4):
            m=[0]*8
            for (f,kk,aa) in ((0,k,a),(0,k2,a),(1,l,b),(1,l2,b)): m[4*f+2*kk+aa]+=1
            low[ix[tuple(m)]]+=sqrt(np.prod([float(fac(x)) for x in m]))/4
    return T,st,nb,v,low,im
def lower(T,st,nb,v,low,wl):       # on words of total length <= 4 the operator Bt of a bond is |0><bt|: Y = 1 + |0><b|, K = Y^T Y; it acts in the block T[0] only
    st,i=st; st=st[i]; bt=low/np.sqrt(v); i0=int(np.where(nb==0)[0][0]); o=np.where((st[:,0]==i0)&(st[:,1]==i0))[0][0]; z=[bt[st[:,s]]*(st[:,1-s]==i0) for s in (0,1)]
    mu,V=np.linalg.eigh(T[0]); rest=np.concatenate([np.linalg.eigvalsh(t) for t in T[1:]]); tp=max(mu.max(),rest.max())**2; lo=min(mu.min(),rest.min())/max(mu.max(),rest.max()); e=mu**2/tp; rest=rest**2/tp; res=[]
    for ws in wl:
        b=ws[0]*z[0]+ws[1]*z[1]; d=2*V[o]*(b@V); X=V*np.sqrt(e); X[o]+=b@X; k=np.clip(np.linalg.eigvalsh(X.T@X),0,None); out=[]
        for m in (1,2,8,64): g=(e**m).sum()+(rest**m).sum(); out.append((log(((k**m).sum()+(rest**m).sum())/g)-m*(e**m@d)/g)/(m*(ws[0]**2+ws[1]**2)))
        res.append((out,0,lo))
    return res
for beta,A in ((1.,(.4,-.3)),(3.,(.7,-.7))):
    r=two_site(beta,2.,A); T=r[0]; sy=max(abs(t-t.T).max() for t in T)/max(abs(t).max() for t in T); o=lower(*r[:5],((.04,.02),(.01,.005)))
    say(r[5]<1e-13 and sy<1e-13 and min(min(x[0]) for x in o)>-5 and abs(o[1][0][3]-o[1][0][2])<.05*abs(o[1][0][3])+.01,'two sites, flux %.1f between the bonds, two groups, beta=%.0f, dim %d: Im %.0e, asymmetry %.0e; (log Tr(SK)^m - log Tr S^m - m<wQ>)/(m|w|^2), m=1,2,8,64: %s | %s'%(A[0]-A[1],beta,sum(len(t) for t in T),r[5],sy,' '.join('%.3f'%x for x in o[0][0]),' '.join('%.3f'%x for x in o[1][0]))+'; lowest eigenvalue of one plane %.1e'%o[0][2])
    del r,T
# (c)
n=9; bonds=[(x+3*y,(x+1)%3+3*y) for y in range(3) for x in range(3)]+[(x+3*y,x+3*((y+1)%3)) for y in range(3) for x in range(3)]; dim=512; ba=np.arange(dim)
def plane(beta,lam,A,c,h=0.):
    H=np.zeros((dim,dim),complex)
    for l,(x,y) in enumerate(bonds):
        ok=((ba>>x)&1==0)&((ba>>y)&1==1); H[ba[ok]^(1<<x)^(1<<y),ba[ok]]-=lam/2*c[l]*np.exp(1j*A[l])
    H=H+H.conj().T-h*np.diag(sum(((ba>>x)&1)-.5 for x in range(n))); e,V=np.linalg.eigh(H); return (V*np.exp(-beta/4*(e-e[0])))@V.conj().T
def pauli(U,a,mask):       # U @ (product of sigma^a over the sites in mask)
    f=ba^mask; R=U[:,f]
    if a==1: bits=np.array([bin(b&mask).count('1') for b in range(dim)]); R=R*((1j)**(bin(mask).count('1')-2*bits))[None,:]
    return R
def tr4(U,x):              # Tr U X1 U X2 U X3 U X4
    return np.vdot((pauli(U,0,x[0])@pauli(U,1,x[1])).conj().T,pauli(U,0,x[2])@pauli(U,1,x[3]))
beta,lam=3.,2.; im=[];imh=[]
fields=[(rng.uniform(-3,3,18),rng.choice([0,1,-1],18)),(np.zeros(18),np.ones(18))]; Us=[plane(beta,lam,*f).astype(np.complex64) for f in fields]
for U,h in ((Us[0],0.),(Us[1],0.),(plane(beta,lam,*fields[0],h=1.),1.)):
    z=tr4(U,(0,0,0,0)).real
    for _ in range(25):
        x=[int(y) for y in rng.integers(0,512,4)]; x[2]^=(1<<8)*((bin(x[0]).count('1')+bin(x[2]).count('1'))%2); x[3]^=(1<<8)*((bin(x[1]).count('1')+bin(x[3]).count('1'))%2)
        t=tr4(U,x); (imh if h else im).append(abs(t.imag)/max(abs(t),1e-4*z))
say(max(im)<1e-2 and np.median(im)<1e-4,'3x3 plane torus, a random field with random signs and the field 0, 50 random sets of letters: |Im|/|K| median %.0e (single precision)'%np.median(im)); say(np.median(imh)>1e-2,'control, must fail: density not 1/2 (h = 1): median %.2f'%np.median(imh))
if 'short' not in sys.argv:
    words=[(-1,0,0)]+[(v,i,j) for v in range(n) for i in range(4) for j in range(i,4)]; par=[((i%2)+(j%2))%2 for v,i,j in words]; Ts=[]
    y=3e-5; d=beta/2; x4=sqrt(4*y); lz=x4/d          # 4 letters, each lam_z d/4; weight of all words with two letters on one bond: (4 x)^2/4 = y
    g=.5+.5*np.cosh(x4); tail=g**9-1-9*y; E=g**9
    rw=np.array([1.]+[sqrt(.5)*(sqrt(lz*d)/2)**2/(sqrt(2) if i==j else 1) for v,i,j in words[1:]])
    for U in Us:
        z=tr4(U,(0,0,0,0)).real; T=np.zeros((91,91)); c0=time.time()
        for a in range(91):
            for b in range(a+1):
                if par[a]!=par[b]: continue
                x=[0]*4
                for v,i,j in (words[a],words[b]):
                    if v>=0: x[i]^=1<<v; x[j]^=1<<v
                T[a,b]=T[b,a]=tr4(U,x).real/z*rw[a]*rw[b]
        Ts.append(T)
    def rot():
        R=np.eye(91)          # random phases on the vertical bonds: rotation of the letters a = 1, 2 at every time step
        for v in range(n):
            t=rng.uniform(-3,3); r4=np.kron(np.eye(2),np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]])); pa=[(i,j) for i in range(4) for j in range(i,4)]; G=np.zeros((10,10))
            for p,(i,j) in enumerate(pa):
                for q,(k,l) in enumerate(pa): G[p,q]=(r4[i,k]*r4[j,l]+r4[i,l]*r4[j,k])/(sqrt(2) if i==j else 1)/(sqrt(2) if k==l else 1)
            s=1+10*v; R[s:s+10,s:s+10]=G
        return R
    zz=[np.trace(np.linalg.matrix_power(T,4)) for T in Ts]; err=4*tail*E**3; q=[]
    for _ in range(4):
        M=np.eye(91); 
        for i in (0,1,0,1): M=M@Ts[i]@rot()
        q.append(abs(np.trace(M))/sqrt(zz[0]*zz[1]))
    say(max(q)+2*err<1,'3x3 plane torus, four planes with two different fields, random vertical phases: quotient %s, error of the cut <= %.1e'%(' '.join('%.8f'%x for x in q),2*err))
print('RESULT: '+('all passed' if not bad else 'FAILED'),' peak MB %.0f, %.0f s'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,time.time()-t0))
