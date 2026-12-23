# Illustration only, no part of the proof: the inequalities of the paper on exactly diagonalised small systems, in floating point.
# Tori with translation-invariant hopping t_xy; directions of length 2 give double bonds (t=2).  usage: exact_tests.py [fold] [chain] [ground] [zz]
# Written by the same AI system as program B, except the last part (zz).
import numpy as np, itertools, sys
rng=np.random.default_rng(20261223); CHECK=[]; ZF,ZB=(1.44,.05,.44,.05),24.
def spin(S):
    n=int(round(2*S+1)); m=np.arange(n)-S            # index = n_x = S+S^z
    sp=np.zeros((n,n))
    for i in range(n-1): sp[i+1,i]=np.sqrt(S*(S+1)-m[i]*(m[i]+1))
    return m,sp
# ---------- A. fold: basis from diagonalising J^2 (no Wigner-Eckart), phases found by propagation, then entrywise signs
def fold(S):
    m,sp=spin(S); n=len(m); I=np.eye(n); Jp=np.kron(sp,I)+np.kron(I,sp); Np=np.kron(sp,I)-np.kron(I,sp); Jz=np.kron(np.diag(m),I)+np.kron(I,np.diag(m)); Nz=np.kron(np.diag(m),I)-np.kron(I,np.diag(m))
    cols=[];lab=[]
    for J in range(int(2*S),-1,-1):                  # lowest-weight vector of each J, then raise
        M=-J; idx=np.nonzero(np.abs(np.diag(Jz)-M)<1e-9)[0]; Jm=Jp.T[:,idx]
        u,s,vt=np.linalg.svd(Jm); v=np.zeros(n*n); v[idx]=vt[-1]; assert np.linalg.norm(Jp.T@v)<1e-10
        for k in range(2*J+1):
            cols.append(v/np.linalg.norm(v)); lab.append((J,M+k)); v=Jp@v
    U=np.array(cols).T.astype(complex); assert np.allclose(U.conj().T@U,np.eye(n*n))
    Js=np.array([l[0] for l in lab]); ph=np.ones(n*n,complex)
    for J in range(int(2*S)-1,-1,-1):                # relative phase J <-> J+1 fixed by one nonzero element of iN^+
        A=(U*ph).conj().T@(1j*Np)@(U*ph); B=A[np.ix_(Js==J+1,Js==J)]; e=B.flat[np.argmax(np.abs(B))]; ph[Js==J]*=np.conj(e)/abs(e)
    U=U*ph; P=U.conj().T@Jp@U/np.sqrt(2); Q=U.conj().T@(1j*Np)@U/np.sqrt(2); Z=U.conj().T@Jz@U; NZ=U.conj().T@Nz@U
    ok=(abs(P.imag).max()<1e-10,P.real.min()>-1e-10,abs(Q.imag).max()<1e-10,Q.real.min()>-1e-10,abs(Z-np.diag(np.diag(Z))).max()<1e-10)
    # hopping identities on two sites
    k=np.kron; a1=k(sp,I);a2=k(I,sp); PP=Jp/np.sqrt(2); QQ=1j*Np/np.sqrt(2)
    X=k(a1,a1.T)+k(a2,a2.T); Y=k(a1,a2.T)+k(a2,a1.T); p1=k(PP,PP.conj().T); q1=k(QQ,QQ.conj().T)
    ok+=(np.allclose(X,p1+q1),np.allclose(Y,p1-q1))
    zz=np.kron(NZ,NZ); zz=zz-np.diag(np.diag(zz)); 
    print('fold S',S,'P>=0,Q>=0 real, J^z diagonal, identities:',ok,'| N^zN^z off-diagonal range %.3f..%.3f'%(zz.real.min(),zz.real.max()),flush=True)
    CHECK.append(all(ok)); return P.real,Q.real,np.diag(Z).real,sp,m
def diam(S,V,ns):       # finite random phases + site dependent field, + second order inequality with random t (graph on V sites)
    P,Q,Z,sp,m=fold(S); D=len(Z); W=-9;W2=-9
    def op(A,x,D): return np.kron(np.kron(np.eye(D**x),A),np.eye(D**(V-1-x)))
    for _ in range(ns):
        b=rng.choice([.3,1,4]); h=rng.uniform(-6,6,V); K0=np.zeros((D**V,)*2,complex); K=K0.copy()
        for x in range(V):
            K0-=np.diag(np.diag(op(np.diag(h[x]*Z),x,D)))
        K+=K0
        for x in range(V):
            for y in range(x):
                t=rng.uniform(0,2); f=rng.uniform(-3,3); pp=op(P,x,D)@op(P.T,y,D); qq=op(Q,x,D)@op(Q.T,y,D)
                K0-=t*(pp+pp.T+qq+qq.T); A=t*(np.exp(1j*f)*pp+np.exp(-1j*f)*qq); K-=A+A.conj().T
        w0=np.linalg.eigvalsh(K0); w=np.linalg.eigvalsh(K); W=max(W,np.log(np.exp(-b*(w-w0[0])).sum())-np.log(np.exp(-b*(w0-w0[0])).sum()))
    CHECK.append(W<=1e-10); print('   log Z(phi)-log Z(0) max over %d samples: %.2e (must be <=0)'%(ns,W),flush=True)
# ---------- B. chain on Gibbs states, sectors of total S^z
def torus(shape):
    sites=list(itertools.product(*[range(l) for l in shape])); V=len(sites); ix={s:i for i,s in enumerate(sites)}; t=np.zeros((V,V))
    for s in sites:
        for j in range(len(shape)):
            for e in (1,-1):
                u=list(s); u[j]=(u[j]+e)%shape[j]; t[ix[s],ix[tuple(u)]]+=1
    qs=[2*np.pi*np.array(k)/np.array(shape) for k in sites]; ph=np.array([[np.exp(1j*np.dot(q,s)) for s in sites] for q in qs])
    return V,len(shape),t,qs,ph
def chain(S,shape,ns,showall=False):
    V,d,tnn,qs,ph=torus(shape); m1,sp=spin(S); n=len(m1); conf=np.array(list(itertools.product(range(n),repeat=V)),dtype=np.int16); tot=conf.sum(1); pw=n**np.arange(V-1,-1,-1)
    NS=int(tot.max())+1; sec=[np.nonzero(tot==k)[0] for k in range(NS)]; pos=np.zeros(len(conf),int)
    for s in sec: pos[s]=np.arange(len(s))
    amp=np.array([sp[i+1,i] for i in range(n-1)]+[0.]); up=[]
    for k in range(NS-1):                            # S_x^+ : sector k -> k+1
        L=[]
        for x in range(V):
            c=conf[sec[k]]; ok=np.nonzero(c[:,x]<n-1)[0]; M=np.zeros((len(sec[k+1]),len(sec[k]))); M[pos[sec[k][ok]+pw[x]],ok]=amp[c[ok,x]]; L.append(M)
        up.append(L)
    def hop(k,t):
        H=np.zeros((len(sec[k]),)*2)
        if k>0:
            for x in range(V):
                Y=sum(t[x,y]*up[k-1][y] for y in range(V) if y!=x and t[x,y]); H-=up[k-1][x]@Y.T
        return H
    g,W=np.polynomial.legendre.leggauss(60); u=(g+1)/2; W=W/2
    res=dict(wrong=0,TW=0,PM=0,z3=9,IR2=0,FB=0,IRfin=0,c=0,GV=9,z1=9,z2=9,mass=9,n0=9,Mdev=0,hb=9,rmin=9,ratio=9,k0=9)
    for it in range(ns):
        kap=float(rng.choice([0,0,.5,4.])); h=-float(rng.choice([0,rng.uniform(0,4*d*S),rng.uniform(.8,1)*4*d*S])); b=float(rng.choice([.4,1.5,6,40])); T=1/b
        t=tnn+kap/V*(1-np.eye(V)); E=[];U=[]
        for k in range(NS): w,v=np.linalg.eigh(hop(k,t)); E.append(w-h*(k-S*V)); U.append(v)
        e0=min(w[0] for w in E); E=[w-e0 for w in E]; Z=sum(np.exp(-b*w).sum() for w in E); p=[np.exp(-b*w)/Z for w in E]
        m=sum(p[k].sum()*(k-S*V) for k in range(NS))/V; zb=-2*m; r=S+m; mf=S*S-m*m
        sz=[m1[conf[s]] for s in sec]; rho=[(U[k]**2)@p[k] for k in range(NS)]
        ze=np.array([4*sum((rho[k]*sz[k][:,0]*sz[k][:,y]).sum() for k in range(NS)) for y in range(V)])
        tau=b*u**3*(10-15*u+6*u*u); wt=b*W*30*u*u*(1-u)**2; F=np.zeros((V,len(tau))); Fr=np.zeros(len(tau)); g0=np.zeros(V); M=np.zeros(V); F00=np.zeros(V); dF0=np.zeros(V); dFb=np.zeros(V)
        for k in range(NS-1):
            loc=np.array([U[k+1].T@up[k][x]@U[k] for x in range(V)])                    # S^+_x between eigenbases
            for q in range(V):
                A=np.abs(np.tensordot(ph[q],loc,axes=(0,0)))**2/V                        # |<j|S_q^+|i>|^2, j in k+1, i in k
                # F_q(tau)=1/Z sum_{i,j} e^{-(b-tau)E_i} e^{-tau E_j} A
                F[q]+=[(np.exp(-ta*E[k+1])@A@np.exp(-(b-ta)*E[k])) for ta in tau]
                if q==0: Fr+=[(np.exp(-(b-ta)*E[k+1])@A@np.exp(-ta*E[k])) for ta in tau]
                g0[q]+=p[k+1]@A@np.ones(len(E[k])); F00[q]+=np.ones(len(E[k+1]))@A@p[k]
                dF0[q]+=np.ones(len(E[k+1]))@A@(p[k]*E[k])-E[k+1]@A@p[k]; dFb[q]+=p[k+1]@A@E[k]-(p[k+1]*E[k+1])@A@np.ones(len(E[k]))
        F/=Z; Fr/=Z; M=dFb-dF0; G=(ph.conj().T@g0/V).real; n0=g0[0]/V                    # G_r=<S_0^+S_r^->
        that=(ph@t[0]).real; Mf=np.array([2*(t[0]*G).sum()-(t[0]*ph[q].real*ze).sum()-h*zb for q in range(V)])
        res['Mdev']=max(res['Mdev'],abs(Mf-M).max(),abs(F00-g0-zb).max()); res['wrong']=max(res['wrong'],abs(Mf+2*h*zb-M).max()); S_ent=-sum((x[x>1e-300]*np.log(x[x>1e-300])).sum() for x in p)/V
        Gn=(tnn[0]*G).sum()/(2*d); zn=(tnn[0]*ze).sum()/(2*d); T_=T*np.log(2*S+1)+kap*S*S/V
        for q in range(1,V):
            Eq=that[0]-that[q]; Aq=(t[0]*(1-ph[q].real)*G).sum(); B=(wt*F[q]*Fr).sum(); res['IR2']=max(res['IR2'],B*Eq**2/(V*Aq))
            f0=F00[q]*g0[0]; fb=g0[q]*F00[0]; c=-dF0[q]*g0[0]+F00[q]*dFb[0]+dFb[q]*F00[0]-g0[q]*dF0[0]
            res['FB']=max(res['FB'],(f0+fb)/(np.sqrt(B*c)+2*T*B)); res['c']=max(res['c'],c/(M[q]*(g0[0]+zb)+M[0]*(g0[q]+zb)))
            eps=(tnn[0]*(1-ph[q].real)).sum(); D=(eps*Gn+kap*n0)/(n0*Eq**2); Mh=M[q]*(1+zb/g0[0])+M[0]*(g0[q]+zb)/g0[0]; res['IRfin']=max(res['IRfin'],(2*g0[q]+zb)/(np.sqrt(D*Mh)+2*T*D))
        if kap==0:                                       # the uniform twist and the lower bound of P_p; the nodes are symmetric, so F[q][::-1] is F_q(b-tau)
            PP=np.array([(wt*F[q]*F[q][::-1]).sum() for q in range(V)]); wp=np.array([sum(np.sin(x)**2 for x in qs[q]) for q in range(V)])
            res['TW']=max(res['TW'],(wp*PP).sum()/V/(d*Gn/2)); rho_=8*g0**2/(np.sqrt(M)+np.sqrt(M+8*T*g0))**2; res['PM']=max(res['PM'],((g0+zb)*rho_/PP).max())
            if S==.5: res['z3']=min(res['z3'],zn-(zb*zb-4*Gn*Gn))
        for mp in np.linspace(-S,S,61): res['GV']=min(res['GV'],2*d*Gn+kap*n0+h*m+T_-((2*d+kap)*(S*S-mp*mp)+h*mp))
        for x in np.linspace(.02,1,25):
            tt=x*r; res['hb']=min(res['hb'],(2*d+kap)*(2*abs(m)+tt)+(2*d*(Gn-mf)-kap*(mf-n0)+T_)/tt-abs(h))
        res['z1']=min(res['z1'],zn-(4*S*S-8*S*r)); res['z2']=min(res['z2'],zn-(4*Gn-4*S*(S+1)+8*m*m)); res['mass']=min(res['mass'],2*S*r-g0.sum()/V); res['n0']=min(res['n0'],mf+2*S/V-n0)
        if kap==0 and b>=6: res['ratio']=min(res['ratio'],n0/mf)
        res['rmin']=min(res['rmin'],r-((4*d*S-abs(h))/(8*d) if kap==0 and b==40 else 0)+2*T_/(4*d*S))
    R=[res[k] for k in ('IR2','FB','c','IRfin','TW','PM')]; L=[res[k] for k in ('GV','hb','z1','z2','mass','n0','rmin')]+([res['z3']] if S==.5 else [])
    print('S=%s %s, %d states: largest ratios (must be <=1): twist with condensate %.3f, convexity step %.4f, c %.4f, bound of gamma_q %.3f, uniform twist %.3f, bound of P_p %.4f'%((S,shape,ns)+tuple(R)))
    print('   smallest slacks (must be >=0): %s; commutator formula against the spectral sum: %.0e, with the wrong sign of the field term: %.2f'%(' '.join('%.1e'%x for x in L),res['Mdev'],res['wrong']),flush=True)
    CHECK.append(max(R)<=1+1e-6 and min(L)>-1e-9 and res['Mdev']<1e-6 and res['wrong']>.1)
# ---------- C. 4x4, S=1/2, ground states of every particle number
def gs44():
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import eigsh
    L=4;V=16; V_,d,tnn,qs,ph=torus((4,4)); Es=[0.]; keep={}
    for N in range(1,10):
        st=np.array([s for s in range(1<<V) if bin(s).count('1')==N]); I=[];J=[]
        for x in range(V):
            for y in range(V):
                if tnn[x,y]:
                    ok=np.nonzero(((st>>x)&1==0)&((st>>y)&1==1))[0]; I.append(ok); J.append(np.searchsorted(st,st[ok]^(1<<x)^(1<<y)))
        I=np.concatenate(I);J=np.concatenate(J); H=csr_matrix((-np.ones(len(I)),(I,J)),shape=(len(st),)*2)
        w,v=eigsh(H,k=1,which='SA') if len(st)>20 else np.linalg.eigh(H.toarray()); Es.append(w[0]); psi=np.abs(v[:,0]); keep[N]=(st,psi)
    for N in range(1,9):
        st,psi=keep[N]; zb=1-2*N/V; G=np.zeros(V); ze=np.zeros(V); G[0]=N/V
        for y in range(V):
            ze[y]=(psi**2*(1-2*(st&1))*(1-2*((st>>y)&1))).sum()
            if y: ok=np.nonzero(((st>>y)&1==1)&(st&1==0))[0]; G[y]=(psi[ok]*psi[np.searchsorted(st,st[ok]^(1<<y)^1)]).sum()
        g0=(ph@G).real; n0=g0[0]/V; mf=(N/V)*(1-N/V); Gn=(tnn[0]*G).sum()/4; zn=(tnn[0]*ze).sum()/4; worst=0
        lo,hi=Es[N]-Es[N-1],Es[N+1]-Es[N]
        for h in (lo,hi):
            Mf=8*Gn-(ph.real@(tnn[0]*ze))-h*zb
            for q in range(1,V):
                eps=(tnn[0]*(1-ph[q].real)).sum(); worst=max(worst,(2*g0[q]+zb)/np.sqrt(Gn/(n0*eps)*(Mf[q]*(1+zb/g0[0])+Mf[0]*(g0[q]+zb)/g0[0])))
        print('4x4 S=1/2 T=0 N=%d: h in [%.4f,%.4f] n0/mf %.4f (n0-1/V part incl.) G/mf %.4f zeta-(ii) %.3f zeta-(i) %.3f  final IR ratio %.4f'%(N,lo,hi,n0/mf,Gn/mf,zn-(4*Gn-3+8*(zb/2)**2),zn-(1-4*N/V),worst),flush=True)
        CHECK.append(worst<1)
# ---------- D. a coupling 2 Delta t_b S^z S^z >= 0 between neighbours destroys the second-order inequality: star with 4 sites, spin 1/2, unequal t_b, Delta=1
def ratio(t,Del,h,b):                                    # largest value of int<W(tau)W>/(2<R>) over real phases on the bonds (0,1),(0,2),(0,3)
    m1,sp=spin(.5); at=lambda A,x:np.kron(np.kron(np.eye(2**x),A),np.eye(2**(3-x))); P=[at(sp,x) for x in range(4)]; Z=[at(np.diag(m1),x) for x in range(4)]
    H=-sum(h[x]*Z[x] for x in range(4))
    for k in range(3): A=P[0]@P[k+1].T; H=H-t[k]*(A+A.T)+2*Del*t[k]*Z[0]@Z[k+1]
    e,U=np.linalg.eigh(H); e=e-e[0]; p=np.exp(-b*e); p/=p.sum(); E=(e[:,None]+e[None]).ravel(); w=np.exp(-b*E); Zz=w.sum(); D=E[:,None]-E[None]
    K=np.where(abs(D)>1e-9,(w[None]-w[:,None])/np.where(abs(D)>1e-9,D,1),b*w[None])/Zz     # Duhamel kernel of two copies
    S_=[U.T@x@U for x in P]; J=[]; R=[]
    for k in range(3):
        X=np.kron(S_[0],S_[k+1].T)+np.kron(S_[0+k+1].T,S_[0]); J.append(X-X.T); R.append(2*t[k]*(p@np.diag(S_[0]@S_[k+1].T)))
    Q=np.array([[t[i]*t[j]*(K*J[i]*J[j]).sum() for j in range(3)] for i in range(3)]); d=1/np.sqrt(2*np.array(R)); return np.linalg.eigvalsh(d[:,None]*Q*d[None])[-1]
if __name__=='__main__':
    P=sys.argv[1:] or ['fold','chain','ground','zz']
    if 'fold' in P:
        for S,V,ns in ((.5,3,12),(1,2,12),(1.5,2,4)): diam(S,V,ns)
        fold(2.); fold(2.5)
    if 'chain' in P: chain(.5,(4,2),16); chain(.5,(3,3),6); chain(.5,(7,),16); chain(1,(5,),16); chain(1.5,(3,),16); chain(2,(3,),30)
    if 'ground' in P: gs44()
    if 'zz' in P:
        r0=ratio((20.1,1.32,20.1),0.,ZF,ZB); r1=ratio((20.1,1.32,20.1),1.,ZF,ZB); print('star, hoppings 20.1, 1.32, 20.1: int<WW>/(2<R>) = %.3f without and %.3f with the coupling S^zS^z (Delta=1); the inequality needs <=1'%(r0,r1)); CHECK.append(r0<=1 and r1>1)
    print('RESULT exact_tests %s %s'%(' '.join(P),'OK' if CHECK and all(CHECK) else 'FAIL')); sys.exit(0 if all(CHECK) else 1)
