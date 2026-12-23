# Second set: the matrix side of Section 4 on d = 3 tori, own program: (4.3), noise identity, (4.4), size of lam, the F-sum of (4.6), the flux inequality used in
# Section 7, for uniform flux h/2e x 2, two tubes, a lump, random fields. W: optimal multiplication operator (relaxation of unit vectors, then scaled below D).
import numpy as np, itertools, resource
rng=np.random.default_rng(3)
def geo(L):
    P=list(itertools.product(range(L),repeat=3)); ix={p:i for i,p in enumerate(P)}
    N=np.array([[ix[tuple((p[j]+(j==m))%L for j in range(3))] for m in range(3)] for p in P]); return P,ix,N,np.array([(-1.)**sum(p) for p in P])
def lap(N,A):
    V=len(N); D=6*np.eye(V,dtype=complex)
    for m in range(3): D[np.arange(V),N[:,m]]-=np.exp(1j*A[:,m]); D[N[:,m],np.arange(V)]-=np.exp(-1j*A[:,m])
    return D
def fieldA(P,L,B12):  # B12[x1,x2] any integer-flux plaquette field, constant in x3: pair phases with curl A = B12 mod 2 pi
    A=np.zeros((len(P),3)); cs=np.vstack([np.zeros(L),np.cumsum(B12,0)])   # A_2(x1,x2)=sum_{x1'<x1}B ; seam A_1(L-1,x2) = -sum_{x2'<x2} total column
    tot=np.concatenate([[0],np.cumsum(cs[L])])
    for i,p in enumerate(P):
        A[i,1]=cs[p[0],p[1]]
        if p[0]==L-1: A[i,0]=-tot[p[1]]
    return A
def curl12(P,ix,L,A):
    g=lambda p,m:A[ix[tuple(v%L for v in p)],m]
    return np.array([g(p,0)+g((p[0]+1,p[1],p[2]),1)-g((p[0],p[1]+1,p[2]),0)-g(p,1) for p in P])
def Mopt(D,m=8,it=3000):
    V=len(D); psi=rng.normal(size=(V,m))+1j*rng.normal(size=(V,m)); psi/=np.linalg.norm(psi,axis=1)[:,None]; h=6*np.eye(V)-D
    for _ in range(it): psi=psi+0*psi; g=h@psi+2*psi; psi=g/np.linalg.norm(g,axis=1)[:,None]
    val=np.real(np.sum(psi.conj()*(D@psi))); W=np.real(np.sum(psi.conj()*(D@psi),1)); W=np.maximum(W,1e-9*max(W.max(),1e-9)); return val,W
sq=lambda M:(lambda w,v:(v*np.sqrt(np.maximum(w,0)))@v.conj().T)(*np.linalg.eigh(M))
j=3.576994; beta=.252731
for L in (4,6):
    P,ix,N,eps=geo(L); V=L**3
    fields={"uniform k=2":np.full((L,L),4*np.pi/L**2)}
    B=np.zeros((L,L)); B[0,0]=np.pi; B[1,0]=np.pi; B[2,2]=2*np.pi; fields["half spread, half tube"]=B
    B=np.zeros((L,L)); B[:2,:2]=np.pi; fields["lump k=2 in 2x2"]=B
    B=np.zeros((L,L)); B[:2,:2]=np.pi/2; B[2:4,2:4]=-np.pi/2; fields["zero net flux, 2 lumps"]=B
    fields["random"]=None; fields["weak random"]="w"
    for nm,Bp in fields.items():
        if Bp is None: A=rng.uniform(-np.pi,np.pi,(V,3))
        elif isinstance(Bp,str): A=rng.normal(size=(V,3))*.05
        else:
            A=fieldA(P,L,Bp); cu=curl12(P,ix,L,A); tgt=np.array([Bp[p[0],p[1]] for p in P]); assert np.allclose(np.exp(1j*(cu-tgt)),1)
        D=lap(N,A); l1=np.linalg.eigvalsh(D)[0]; M,W=Mopt(D); r=np.diag(W**.5); Di=np.linalg.inv(D)
        ch=np.linalg.eigvalsh(r@Di@r)[-1]; W=W/max(ch,1)*.9999; r=np.diag(W**.5); w=np.diag(W); Gm=r@Di@r; ge,gv=np.linalg.eigh(Gm); s=.6; n=24
        F=.5*(Di+np.outer(eps,eps)*Di); e43=eno=0; vio=-9; val=np.ones(V); last=None; Vh=np.eye(V,dtype=complex); nm_=0; anti=0
        for k in range(n+1):
            sig=s*k/n; f=(1-sig*ge); That=.5*Di@r@((gv*f**-.5)@gv.conj().T)@r; Vhx=np.diag(W**-.5)@((gv*f**.5)@gv.conj().T)@r
            e43=max(e43,abs(That.conj().T@D@Vhx-w/2).max()); X=np.linalg.inv(D-sig*w); eno=max(eno,abs(That.conj().T@D@That-.25*w@X@w).max())
            om2=.5*(X+np.outer(eps,eps)*X); Nn=w@om2@w; Nh=sq(Nn); vio=max(vio,np.trace(Nh).real/((1-sig)**-.5*np.sum(W*np.diag(F).real**.5)))
            if k: val+=(np.diag(Nh).real+last)/2*s/n/(2*j**.5); vio2=(val/(1+(6/j)**.5*(1-(1-sig)**.5))).max()
            last=np.diag(Nh).real; m_=np.diag(W**-.5)@(That.conj().T@D)@np.diag(W**-.5); nm_=max(nm_,np.linalg.norm(m_,2)*2*(1-sig)**.5)
            # the choice of [XY]: That^*D Vh = Z om (up to the order): hermitian part W/2 only
            if k==n//2:
                oh=sq(np.linalg.inv(om2)); ow,ov=np.linalg.eigh(oh); Zm=ov@((ov.conj().T@w@ov)/(ow[:,None]+ow[None,:]))@ov.conj().T; Q=Zm@oh; anti=np.linalg.norm(np.diag(W**-.5)@Q@np.diag(W**-.5),2)
        eff=np.sum(W*np.diag(F).real**.5)/W.sum(); line=f"L={L} {nm}: l1={l1:.4g} M={M:.4g} sumW={W.sum():.4g} (4.3) err {e43:.1e} noise err {eno:.1e} (4.4) ratio {vio:.4f} lam ratio {vio2:.4f} |m| ratio {nm_:.4f} [XY] choice |m|={anti:.3g}; sum W F^.5/sum W={eff:.4f} (beta^.5={beta**.5:.4f})"
        if isinstance(Bp,np.ndarray):
            # planes are independent copies: M_P from the plane operator
            A2=A.copy(); D2=lap(N,A2)
            pl=[i for i,p in enumerate(P) if p[2]==0]; Dp=D[np.ix_(pl,pl)]-2*np.eye(len(pl)); Mp=min(Mopt(Dp+0j,m=6,it=4000)[0] for _ in range(2)) if True else 0
            best=9
            for sh in (0,): 
                B2=np.where(Bp>np.pi,Bp,Bp); k_=round(B2.sum()/(2*np.pi)); best=(Mp/2)**.5+np.sqrt((B2**2).sum())/(2*np.pi)
            line+=f"; plane: M_P={Mp:.4g}, k={k_}: {abs(k_)**.5:.4f} <= {best:.4f}, L*M_P/M={L*Mp/M:.4f}"
        print(line,flush=True)
print("RESULT done MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
