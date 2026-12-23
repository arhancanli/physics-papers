# Exact diagonalisation of small boxes with the frozen crystal outside, all particle numbers, random hopping phases; ground and Gibbs states.
import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, math
rng=np.random.default_rng(7); NN=[(1,0),(0,1),(-1,1)]; KAP=1527/140
def geom(L):
    S=[(i,j) for i in range(L) for j in range(L)]; ix={s:k for k,s in enumerate(S)}; col=lambda x:(x[0]+2*x[1])%3
    T=[]
    for i in range(-1,L):
        for j in range(-1,L):
            for vs in (((i,j),(i+1,j),(i,j+1)),((i+1,j),(i,j+1),(i+1,j+1))):
                if any(v in ix for v in vs): T.append(vs)
    ext=np.array([sum(col(v)==0 for v in vs if v not in ix) for vs in T]); inc=np.zeros((len(T),L*L),int)
    for t,vs in enumerate(T):
        for v in vs:
            if v in ix: inc[t,ix[v]]=1
    B=[(ix[s],ix[(s[0]+d[0],s[1]+d[1])],k) for s in S for k,d in enumerate(NN) if (s[0]+d[0],s[1]+d[1]) in ix]
    near=lambda a,b: (a[0]-b[0],a[1]-b[1]) in set(NN)|{(-x,-y) for x,y in NN}|{(0,0)}
    return S,ix,col,T,ext,inc,B,near
def basis(L,g):
    d=(g+1)**(L*L); occ=np.zeros((d,L*L),np.int8); k=np.arange(d)
    for s in range(L*L): occ[:,s]=k%(g+1); k=k//(g+1)
    return occ
def hopping(L,g,B,occ,tau):
    d=len(occ); pw=(g+1)**np.arange(L*L); n=(occ>0).astype(np.int64); cum=np.concatenate([np.zeros((d,1),int),np.cumsum(n,1)],1); R,C,X,BB=[],[],[],[]
    for b,(x,y,k) in enumerate(B):   # c*_x c_y + h.c., amplitude tau[k,s]
        lo,hi=min(x,y),max(x,y); sg=1-2*((cum[:,hi]-cum[:,lo+1])%2)
        for s in range(1,g+1):
            for (p,q,z) in ((x,y,tau[k,s-1]),(y,x,np.conj(tau[k,s-1]))):
                i=np.nonzero((occ[:,q]==s)&(occ[:,p]==0))[0]; j=i+s*pw[p]-s*pw[q]
                R.append(j);C.append(i);X.append(-z*sg[i]);BB.append(np.full(len(i),b))
    return np.concatenate(R),np.concatenate(C),np.concatenate(X),np.concatenate(BB)
def contours(L,T,ext,inc,n,near,S):
    # per charge configuration: contour id of each triangle, F_g, N[V] as site mask
    nt=ext+inc@n; bad=[t for t in range(len(T)) if nt[t]!=1]; seen={}; out=[]
    for t0 in bad:
        if t0 in seen: continue
        seen[t0]=len(out); st=[t0]; g=[t0]
        while st:
            t=st.pop()
            for u in bad:
                if u not in seen and set(T[t])&set(T[u]): seen[u]=len(out); st.append(u); g.append(u)
        V={v for t in g for v in T[t]}; out.append((g,int(sum((nt[t]-1)**2 for t in g)),V,[k for k,s in enumerate(S) if any(near(s,v) for v in V)]))
    return nt,out
def run(L,g,ts,Vv=1.0,therm=(),amp=False):
    S,ix,col,T,ext,inc,B,near=geom(L); occ=basis(L,g); d=len(occ); N=(occ>0).astype(int)
    tau=np.exp(2j*np.pi*rng.random((3,g))); R,C,X,BB=hopping(L,g,B,occ,tau); H0=sp.csr_matrix((X,(R,C)),(d,d)); assert abs(H0-H0.getH()).max()<1e-12
    nt=ext+N@inc.T; Fcl=((nt-1)**2).sum(1)   # H_cl = V/4 F + const at mu=3V/2
    key=N@(1<<np.arange(L*L)); uniq,inv=np.unique(key,return_inverse=True); nT=len(T)
    Gu=np.zeros((len(uniq),nT)); NVu=np.zeros((len(uniq),nT,L*L),bool)
    for u,k in enumerate(uniq):
        n=(k>>np.arange(L*L))&1; _,cs=contours(L,T,ext,inc,n,near,S)
        for (gm,Fg,V,NV) in cs:
            for t in gm: Gu[u,t]=Fg; NVu[u,t,NV]=True
    G=Gu[inv]; Bx=np.array([b[0] for b in B]); By=np.array([b[1] for b in B])
    phase0=np.array([[ (nt[:,t]==1)&((N[:,[ix[v] for v in T[t] if v in ix and col(v)==0]].sum(1)+sum(1 for v in T[t] if v not in ix and col(v)==0))==1)] for t in range(nT)])[:,0,:].T
    def stats(pr,t,lab):
        eG=pr@G; D=int(eG.argmax()); E=24*t*t/(0.25-(KAP-2)*t)**2 if 0.25>(KAP-2)*t else math.inf
        w=1-(pr@phase0).mean(); lhs=[];
        for D in range(nT):
            tch=NVu[inv[C],D,Bx[BB]]|NVu[inv[C],D,By[BB]]; badm=G[R,D]>0; badn=G[C,D]>0
            M=np.bincount(C[tch&badn],minlength=d); K=np.bincount(C[tch&badn&~badm],minlength=d); assert K.max()<=12 and (M<=KAP*G[:,D]+1e-9).all()
            y=pr@K; lhs.append((0.25*Vv*eG[D]-t*(pr@M-y+math.sqrt(12*y))))
        print('RESULT %s L=%d g=%d t/V=%s: fraction not in phase 0 = %.6f (bound at T=0: %.4f), largest <G_D> = %.5f (bound at T=0: %.4f), (5.5) holds: %s, below the bound: %s'%(lab,L,g,'%.4f'%t if Vv else 'inf',w,.375*E,eG.max(),E,max(lhs)<=1e-12,bool(eG.max()<=E)))
    for t in ts:
        H=t*H0+sp.diags(0.25*Vv*Fcl.astype(float)); 
        if d<3000: w,U=np.linalg.eigh(H.toarray()); psi=U[:,0]
        else: w,U=sl.eigsh(H.tocsr(),k=1,which='SA'); psi=U[:,0]
        stats(abs(psi)**2,t,'ground')
        for Te in therm:
            p=np.exp(-(w-w[0])/Te); p/=p.sum(); stats((abs(U)**2)@p,t,'thermal T=%.3f'%Te)
    if amp:  # A_xi as explicit matrices, random states
        t=.1; Hc=.25*Fcl.astype(float); wm=0; cnt=0; pw=(g+1)**np.arange(L*L); H=(t*H0+sp.diags(Hc)).tocsr(); T1=(t*H0).tocsr(); worst=-9; var=0
        for u in rng.permutation(len(uniq))[:amp]:
            n=(uniq[u]>>np.arange(L*L))&1; _,cs=contours(L,T,ext,inc,n,near,S)
            for (gm,Fg,V,NV) in cs[:1]:
                fr=[k for k in range(L*L) if k not in NV]; pat=occ[rng.choice(np.nonzero(inv==u)[0])]
                I=np.nonzero((occ[:,NV]==pat[NV]).all(1))[0]
                # small boxes: all components that keep sites outside N[V] have shift 0 (checked by F below); annihilate N[V], create reference
                new=[k for k in NV if col(S[k])==0]; J=I-(occ[I][:,NV]*pw[NV]).sum(1)+sum(pw[k] for k in new)
                # sign: remove occupied modes of N[V] in site order, then create reference modes in site order
                nb=lambda O,k:(O[:,:k]>0).sum(1)
                O=occ[I].copy(); e=np.zeros(len(I),int)
                for k in NV:
                    if pat[k]: e+=nb(O,k); O[:,k]=0
                for k in new[::-1]: e+=nb(O,k); O[:,k]=1
                assert (O@pw==J).all()
                if not (Fcl[I]-Fcl[J]==Fg).all(): var+=1; continue
                A=sp.csr_matrix((1.0-2*(e%2),(J,I)),(d,d)); P=sp.csr_matrix((np.ones(len(I)),(I,I)),(d,d))
                wm=max(wm,abs(A.T@A-P).max(),abs(A.T@T1@A-P@T1@P).max())
                psi=rng.normal(size=d)+1j*rng.normal(size=d); psi*=np.exp(-rng.uniform(0,3)*Fcl/4); psi/=np.linalg.norm(psi)
                a=A@psi; q=P@psi; lhs=(a.conj()@(H@a)).real-(q.conj()@(H@psi)).real+.25*Fg*np.linalg.norm(q)**2
                tb=np.isin(Bx[BB],NV)|np.isin(By[BB],NV); inP=np.zeros(d,bool); inP[I]=True; sel=tb&inP[R]
                per=np.zeros(len(B),complex); np.add.at(per,BB[sel],(psi[R].conj()*t*X*psi[C])[sel]); worst=max(worst,lhs-abs(per).sum()); cnt+=1
        print('RESULT operator identity L=%d g=%d: %d contours, A*A=P and A*TA=PTP: %s, inequality (5.2) on random states: %s'%(L,g,cnt,wm<1e-12,worst<1e-12))
if __name__=='__main__':
    run(3,1,[.01,.018],therm=(.01,.015),amp=150); run(3,2,[.01,.018],amp=60); run(4,1,[.01,.018])
    run(3,1,[.01],Vv=0.0)   # control: no repulsion, the bound of the theorem must fail
