# Test 1 of Section 2 (floating point, all 2^16 monomer sets). usage: torus_1.py D SIDE, with SIDE^D = 16: (2,4) or (4,2). About 70 MB.
# On the torus of side 2 the two links between neighbours are both counted.
import numpy as np, sys, itertools, resource
def setup(d,L):
    V=L**d; X=[tuple((n//L**k)%L for k in range(d)) for n in range(V)]; idx={x:i for i,x in enumerate(X)}
    D=np.zeros((V,V)); B=[]
    for i,x in enumerate(X):
        for mu in range(d):
            eta=(-1)**sum(x[:mu]); y=list(x); y[mu]+=1; s=1
            if y[mu]==L: y[mu]=0; s=-1
            j=idx[tuple(y)]; D[i,j]+=.5*eta*s; D[j,i]-=.5*eta*s; B.append((i,j))
    return V,X,D,B
def dets(D):
    V=len(D); bits=((np.arange(1<<V)[:,None]>>np.arange(V))&1).astype(bool); a=np.empty(1<<V)
    for st in range(0,1<<V,4096):
        b=bits[st:st+4096]; A=np.where(b[:,:,None]&b[:,None,:],D,0.0); k=np.arange(V); A[:,k,k]+=~b
        a[st:st+4096]=np.linalg.det(A)
    return a   # a[F]=det D_F
def monomer(D,B,G):
    V=len(D); f=dets(D); full=(1<<V)-1; N=np.arange(1<<V); a=f[full^N]
    for i,j in B:
        m=(1<<i)|(1<<j); s=(N&m)==0; a=a.copy(); a[N[s]]+=G*a[N[s]|m]
    return a   # a[N]= weight of all configurations whose monomer set is exactly N (factor m^|N| left out)
def main(d,L):
    V,X,D,B=setup(d,L); N=np.arange(1<<V); pc=np.array([bin(n).count('1') for n in range(1<<V)]); X_=np.array(X); eps=(-1.0)**X_.sum(1)
    P=[np.array(p) for p in itertools.product(*[2*np.pi*np.arange(L)/L]*d)]
    bad=0; nchk=0; mg=[9e9]*6
    for G in (0.05,0.3,1.0,3.9,12.0):
        a=monomer(D,B,G); mn=a.min(); bad+=mn<-1e-9*a.max()
        for m in (0.0,0.02,0.3,1.5):
            w=a*(m**pc if m>0 else (pc==0)); Z=w.sum()
            def ev(S):
                s=(N&S)==S
                return (a[s]*((m**(pc[s]-bin(S).count('1'))) if m>0 else (N[s]==S))).sum()/Z
            c=np.array([[ev((1<<i)|(1<<j)) if i!=j else 0.0 for j in range(V)] for i in range(V)]); M=ev(1)
            for p in P:
                E=(1-np.cos(p)).sum()
                if E<1e-9: continue
                ph=np.exp(1j*X_@p); ch=(ph.conj()@c@ph).real/V; ph2=ph*eps; ct=-(ph2.conj()@c@ph2).real/V
                mg[0]=min(mg[0],1/(2*G*E)-ch); mg[1]=min(mg[1],1/(2*G*E)-ct); nchk+=2
            if m>0: mg[2]=min(mg[2],-abs((eps@c@eps)/V+M/m)); chi=0
            z=Z**(1/V); rng=np.random.default_rng(1)
            for _ in range(60):
                S=int(rng.integers(1,1<<V)); mg[3]=min(mg[3],z**(-bin(S).count('1'))/max(ev(S),1e-300)-1); nchk+=1
            w0=a*(pc==0); 
            if m>0: # Lee-Yang consequence <M>_m <= m chi_0
                c0=sum(a[(1<<0)|(1<<j)] for j in range(1,V))/a[0]; mg[4]=min(mg[4],m*c0-M)
            mg[5]=min(mg[5],1/(2*d*G)-M*M)
        # two-point function by source and by self-avoiding walks, m=0.3 and m=0
        for m in (0.0,0.3):
            pw=(m**pc if m>0 else (pc==0)*1.0); Z=(a*pw).sum(); nb=[np.nonzero(D[i])[0] for i in range(V)]
            for y in (1,3,V-1):
                x=0; DJ=D.copy(); DJ[y,x]+=1.0; aJ=monomer(DJ,B,G); s1=((aJ-a)*pw).sum()/Z
                tot=0.0; st=[(x,1<<x,1.0)]
                acc={}
                while st:
                    v,S,wt=st.pop()
                    if v==y: acc[S]=acc.get(S,0)+wt; continue
                    for u in nb[v]:
                        if not (S>>u)&1: st.append((u,S|(1<<u),-wt*D[v,u]))
                for S,wt in acc.items():
                    s=(N&S)==S; tot+=wt*(a[s]*((m**(pc[s]-bin(S).count('1'))) if m>0 else (N[s]==S))).sum()/Z
                bad+=abs(tot-s1)>1e-9; nchk+=1
            if G in (0.3,3.9): print('  S(0,y) source vs walks',G,m,y,s1,tot)
        r=np.roots([a[pc==k].sum() for k in range(V,-1,-1)]); bad+=np.abs(r.real).max()>1e-4*np.abs(r).max()
    print('RESULT torus 1','PASS' if bad==0 and min(mg[0],mg[1],mg[3],mg[4],mg[5])>-1e-9 and mg[2]>-1e-8 else 'FAIL','d',d,'L',L,'checks',nchk,'bad',bad,'min margins: IR long %.3e IR trans %.3e Ward %.1e chessboard %.3e LeeYang %.3e M^2 %.3e'%tuple(mg),'MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
main(int(sys.argv[1]),int(sys.argv[2]))
