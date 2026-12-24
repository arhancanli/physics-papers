# Equal sides. Floating point.
# T1 Lemma 10.2: W_1 <= D and its cost, unequal blocks. T2 Lemma 10.5: gradient and Laplacian of Y. T3 Lemma 10.6 (twist).
# T4 vortex pair on the boundary between sectors: slope of Y in ln n. T5 Lemmas 10.2 and 4.1 (blocks) as operator inequalities on a ring of 6 rotors.
# Controls: T1 factor (1+1/b)(1+3/b) larger; T5 0.3 of the cost. Both must fail.
import numpy as np, itertools, resource, sys
import scipy.sparse as sp, scipy.sparse.linalg as sl
rng=np.random.default_rng(5); ok=True
def cuts(L,n):
    b=L//n; ln=[b+1]*(L-n*b)+[b]*(n-(L-n*b)); return b,np.repeat(np.arange(n),ln),np.array(ln)
def blocks(L,n,d):
    b,own,ln=cuts(L,n); X=np.indices((L,)*d).reshape(d,-1)
    B=np.zeros(L**d,int)
    for i in range(d): B=B*n+own[X[i]]
    return b,B,X,own,ln
def nbr(n,d):
    G=np.arange(n**d).reshape((n,)*d); return [(G.ravel(),np.roll(G,-1,i).ravel()) for i in range(d)]
# T1
for L,n,d in ((14,4,2),(16,5,2),(18,3,2),(8,3,3),(10,4,3)):
    b,B,X,own,ln=blocks(L,n,d); V=L**d; I=np.arange(V).reshape((L,)*d)
    D=np.zeros((V,V))
    for i in range(d):
        j=np.roll(I,-1,i).ravel(); k=I.ravel()
        D[k,k]+=1; D[j,j]+=1; D[k,j]-=1; D[j,k]-=1
    e=np.zeros((V,n**d)); e[np.arange(V),B]=1; e/=e.sum(0)
    M=np.hstack([e[:,p]-e[:,q] for p,q in nbr(n,d)])
    W=b**(d-1)/(b+1)*M@M.T
    lo=np.linalg.eigvalsh(D-W)[0]; sq=lambda A:np.sqrt(np.clip(np.linalg.eigvalsh(A),0,None)).sum()
    C=sq(D)-sq(D-W); bd=2**.5*d*n**d/b
    top=np.linalg.eigvalsh(D-1.0*(b+1)/b*(1+3/b)*W)[0]
    print('T1',(L,n,d),'min eig D-W1 %.2e  cost %.3f <= %.3f  control(larger factor) %.3f'%(lo,C,bd,top)); ok&=lo>-1e-9 and C<=bd
# coarse functional
def coarse(th,B,N): 
    c=np.bincount(B,minlength=N); u=np.exp(1j*th); return (np.bincount(B,u.real,N)+1j*np.bincount(B,u.imag,N))/c,c
def Yof(a,n,d,a1s,g):
    return sum((abs(a[p]-a[q])**2).sum() for p,q in nbr(n,d))+g*(np.clip(a1s-abs(a)**2,0,None)**2).sum()
def winds(a,n,d,rho,del_):
    A=a.reshape((n,)*d); out=[]
    for i in range(d):
        A1=np.roll(A,-1,i); good=((abs(A)>=rho)&(abs(A-A1)<=del_)).all(axis=i)
        w=np.rint(np.angle(A1*np.conj(A)+1e-300).sum(axis=i)/2/np.pi).astype(int); out.append((good,w))
    return out
# T2
wr=0;wl=0;fd=0
for L,n,d in ((40,5,2),(33,8,2),(20,4,3)):
    b,B,X,own,ln=blocks(L,n,d); V=L**d; N=n**d
    for tr in range(30):
        amp=[0,.3,1,2,3.2][tr%5]; k=rng.integers(-1,2,d)
        th=2*np.pi*(k@X)/L+amp*rng.uniform(-1,1,V)+(tr%3)*rng.uniform(-1,1,N)[B]
        a1s=rng.uniform(.1,.9); g=rng.uniform(.01,1)
        def comp(th):
            a,c=coarse(th,B,N); G=np.zeros(N,complex); 
            for p,q in nbr(n,d):
                np.add.at(G,p,2*(a[p]-a[q])); np.add.at(G,q,2*(a[q]-a[p]))
            G+=g*(-4)*np.clip(a1s-abs(a)**2,0,None)*a
            return Yof(a,n,d,a1s,g),(np.conj(1j*np.exp(1j*th))*G[B]).real/c[B]
        Y,gr=comp(th); wr=max(wr,(gr**2).sum()/(32*d*Y/b**d))
        lap=0
        for x in rng.integers(0,V,12):
            h=1e-3; tp=th.copy();tp[x]+=h;tm=th.copy();tm[x]-=h
            Yp,gp=comp(tp);Ym,gm=comp(tm); fd=max(fd,abs((Yp-Ym)/2/h-gr[x])/(1e-6+abs(gr).max())); lap+=abs(gp[x]-gm[x])/2/h
        wl=max(wl,lap/12*V/(60*N))
print('T2 |grad Y|^2/bound max %.3f, |lap Y|/bound max %.3f, finite difference error %.1e'%(wr,wl,fd)); ok&=wr<=1 and wl<=1 and fd<1e-2
# T3
w3=0;bad=0;cnt=0
for L,n,d in ((200,20,2),(210,25,2),(48,12,3)):
    b,B,X,own,ln=blocks(L,n,d); V=L**d;N=n**d
    for tr in range(12):
        k0=rng.integers(-1,2,d);k=rng.integers(-1,2,d)
        th=2*np.pi*(k0@X)/L+rng.uniform(-1,1,V)*1.0+.3*np.sin(2*np.pi*X[0]/L+rng.uniform(0,6))
        a,_=coarse(th,B,N); a2,_=coarse(th+2*np.pi*(k@X)/L,B,N); nk=max(np.sqrt((k**2).sum()),1e-9)
        y,y2=(np.sqrt(Yof(z,n,d,.6,.3)) for z in (a,a2)); w3=max(w3,abs(y-y2)/(38*nk*n**((d-2)/2)))
        for i,((g1,v1),(g2,v2)) in enumerate(zip(winds(a,n,d,.5,.75),winds(a2,n,d,.5,.75))):
            m=g1&g2; cnt+=m.sum(); bad+=(v2-v1!=k[i])[m].sum()
print('T3 |change of sqrt Y|/bound max %.3f; lines checked %d, wrong winding shift %d'%(w3,cnt,bad)); ok&=w3<=1 and bad==0 and cnt>1000
# T4 vortex pair at distance n/2 across direction 2, div-free phases, windings 0 and 1 on the two halves
prev=None
for n in (16,32,64,128,256):
    q=2*np.pi*np.fft.fftfreq(n); qx,qy=np.meshgrid(q,q,indexing='ij'); lam=4-2*np.cos(qx)-2*np.cos(qy); lam[0,0]=1
    m=np.zeros((n,n)); m[0,0]=1; m[0,n//2]=-1
    f=np.fft.fft2(2*np.pi*m)/lam; f[0,0]=0; psi=np.fft.ifft2(f).real
    a1=-(psi-np.roll(psi,1,1)); a2=psi-np.roll(psi,1,0)     # curl = -+ 2 pi m on plaquettes
    s=a1.sum(0); sh=(np.pi if abs(s[1]/np.pi-round(s[1]/np.pi))<1e-6 else 0)
    a1=a1+sh/n; lines=np.rint(a1.sum(0)/2/np.pi).astype(int)
    Y=(2-2*np.cos(a1)).sum()+(2-2*np.cos(a2)).sum()
    print('T4 n=%d windings of lines: %s  Y=%.3f  step per ln n: %s (4 pi = 12.566)'%(n,{int(p):int(q) for p,q in zip(*np.unique(lines,return_counts=True))},Y,'' if prev is None else '%.3f'%((Y-prev)/np.log(2)))); 
    last=None if prev is None else (Y-prev)/np.log(2); prev=Y
ok&=abs(last-4*np.pi)<.1
# T5 ring of 6 rotors, 3 blocks of 2
def basis(M,nm,Q):
    st=[s for s in itertools.product(range(-nm,nm+1),repeat=M) if sum(s)==Q]; return st,{s:i for i,s in enumerate(st)}
def hop(st,ix,x,y):
    r=[];c=[]
    for i,s in enumerate(st):
        t=list(s);t[x]+=1;t[y]-=1;j=ix.get(tuple(t))
        if j is not None:r.append(j);c.append(i)
    return sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(len(st),)*2)
low=lambda A:sl.eigsh(A,k=1,which='SA',tol=1e-9,maxiter=20000)[0][0]
M=6;n=3;b=2;own=np.repeat(np.arange(3),2); wA=wB=9;cA=cB=9
P=2*np.pi*np.arange(1,M)/M; IM=((2-2*np.cos(P))**-.5).sum()/M
S=np.roll(np.eye(M),1,0); D=2*np.eye(M)-S-S.T
e=np.array([(own==j)/2. for j in range(3)]).T; m=np.stack([e[:,j]-e[:,(j+1)%3] for j in range(3)],1)
W1=1/(b+1)*m@m.T; W1x=1/b*m@m.T     # proved factor 1/(b+1); equal blocks allow 1/b
sq=lambda A:np.sqrt(np.clip(np.linalg.eigvalsh(A),0,None)).sum()
for Q in (0,1,2):
    st,ix=basis(M,3,Q); one=sp.identity(len(st)); h={(x,y):hop(st,ix,x,y) for x in range(M) for y in range(M) if x!=y}
    form=lambda W:sum(W[x,y]*(h[y,x] if x!=y else one) for x in range(M) for y in range(M) if abs(W[x,y])>1e-14)
    n2=sp.diags([float(sum(z*z for z in s)) for s in st]); a2={j:form(np.outer(e[:,j],e[:,j])) for j in range(3)}
    for UJ in (.3,2.,6.):
        H=UJ/2*n2-.5*sum(h[x,(x+1)%M]+h[(x+1)%M,x] for x in range(M)); r=UJ/2
        if Q==0: E0=globals().setdefault('E0s',{}); E0[UJ]=low(H)
        E=E0s[UJ]
        for W in (W1,W1x):
            C=sq(D)-sq(D-W); v=[low(H-.5*form(W)+f*r**.5*C*one)-E for f in (1,.3)]; wA=min(wA,v[0]);cA=min(cA,v[1])
        for t,mu in ((.2,.1),(.5,.3),(1.,1.),(.8,5.)):
            for Sset in ((0,),(0,1),(0,1,2)):
                for f in (1,.3):
                    g=sum(t*mu*2*2*((1-t/2)/(1+mu)*(one-a2[j])-f*r**.5*IM*one) for j in Sset)  # lam=4 sin^2(pi/4)=2, |beta|=2
                    v=low(H-g)-E
                    if f==1:wB=min(wB,v)
                    else:cB=min(cB,v)
print('T5 (A) min slack %.4f control %.4f; (B) min slack %.4f control %.4f'%(wA,cA,wB,cB)); ok&=wA>-1e-7 and wB>-1e-7 and cA<0 and cB<0
mem=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
print('RESULT','PASS' if ok else 'CHECK','memory %.0f MB'%mem)
