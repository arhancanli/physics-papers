# Second set: the WHOLE chain of Section 4 + 6 for the smallest block that satisfies (H1): one orbital with attraction (pentagon -> 1 site,
# Dl = 1, J_0 = 4/U), only hopping lam, no pair hopping, ring of 4 points (256 states). Everything by exact matrices, no Monte Carlo:
# D_x of [PS] (DB) from the spectrum of H_A, dressing U_, averaged evolution of rho, of G_x = E[conj(f_x) rho] and of E ff^*.
import numpy as np, scipy.linalg as la, scipy.sparse as sp, resource, sys
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
rng=np.random.default_rng(5); n=4; dim=4**n
I2=sp.identity(2); Z=sp.diags([1.,-1.]); a=sp.csr_matrix([[0,1.],[0,0]])
def mode(j):
    m=sp.identity(1)
    for i in range(2*n): m=sp.kron(m, Z if i<j else (a if i==j else I2))
    return m.tocsr()
c=[[mode(2*x+s) for s in (0,1)] for x in range(n)]
num=[[(c[x][s].T@c[x][s]) for s in (0,1)] for x in range(n)]
q=[(num[x][0]-num[x][1])@(num[x][0]-num[x][1]) for x in range(n)]
Sm=[(c[x][1]@c[x][0]).tocsr() for x in range(n)]; Sp=[m.T.tocsr() for m in Sm]
one=sp.identity(dim).tocsr()
bonds=[(x,(x+1)%n) for x in range(n)]; sg=[1,1,1,-1]     # (-1)^{L/2-1} = -1 on the seam
eps=np.array([1,-1,1,-1.]); U=1.0
qd=[m.diagonal() for m in q]; kd=(U/2)*sum(qd)
def T_b(i,A):
    x,y=bonds[i]; return -sg[i]*sum(np.exp(.5j*A[i])*(c[x][s].T@c[y][s])+np.exp(-.5j*A[i])*(c[y][s].T@c[x][s]) for s in (0,1))
def H(A,lam): return (sp.diags(kd)+lam*sum(T_b(i,A) for i in range(n))).toarray()
def dressing(A):
    W=0
    for i,(x,y) in enumerate(bonds):
        kb=(U/2)*(qd[x]+qd[y]); Pb=(kb<1e-9)*1.; inv=np.where(kb>1e-9,1/np.maximum(kb,1e-9),0)
        yb=-(sp.diags(inv)@T_b(i,A)@sp.diags(Pb)); W=W+yb-yb.conj().T
    return W.toarray()
def words(A,lam,l):   # D_x = lam sum int_{-l/2<t'<t<l/2} rho(t-t') a(t) a(t'); rho_{dn,up} = e^{-sU/2} = -rho_{up,dn}
    E,V=np.linalg.eigh(H(A,lam)); out=[]
    def J(al,be):     # int_{-h}^{h} dt e^{al t} int_{-h}^{t} dt' e^{be t'}
        h=l/2; f=lambda z: np.where(abs(z)<1e-7,2*h,2*np.sinh(h*z)/np.where(abs(z)<1e-7,1,z))
        be=np.where(abs(be)<1e-6,1e-6,be); return (f(al+be)-np.exp(-h*be)*f(al))/be
    for x in range(n):
        cu,cd=[V.conj().T@(c[x][s]@V) for s in (0,1)]; M=np.zeros((dim,dim),complex)
        for k in range(dim):
            r=np.abs(cd[:,k])+np.abs(cu[:,k])>1e-13; s_=np.abs(cd[k])+np.abs(cu[k])>1e-13
            if not r.any() or not s_.any(): continue
            g=J((E[r]-E[k]-U/2)[:,None],(E[k]-E[s_]+U/2)[None,:])
            M[np.ix_(r,s_)]+=(np.outer(cd[r,k],cu[k,s_])-np.outer(cu[r,k],cd[k,s_]))*g
        out.append(lam*(V@M@V.conj().T))
    return out
def lap(A):
    D=2*np.eye(n,dtype=complex)
    for i,(x,y) in enumerate(bonds): D[x,y]-=np.exp(1j*A[i]); D[y,x]-=np.exp(-1j*A[i])
    return D
msq=lambda M:(lambda w,v:(v*np.sqrt(np.maximum(w,0)))@v.conj().T)(*np.linalg.eigh(M))
j=1+3**.5
def run(A,lam,W,l=12.,s=.5,steps=24,bare=False,rev=False):
    D=lap(A); Di=np.linalg.inv(D); w=np.diag(W); r=np.diag(np.sqrt(W)); Gm=r@Di@r; ge,gv=np.linalg.eigh(Gm)
    dsg=s/steps; grid=np.arange(2*steps+1)*dsg/2      # half steps for RK4
    N12=[]; That=[]
    for sig in grid:
        om2=np.linalg.inv(D-sig*w); om2=.5*(om2+np.outer(eps,eps)*om2); N12.append(msq(w@om2@w))
        That.append(.5*Di@r@((gv*(1-sig*ge)**-.5)@gv.conj().T)@r)
    lm=np.zeros((len(grid),n)); val=np.ones(n)          # e^{2lam} = 1 + int (N^{1/2})_xx/(2 j^{1/2})
    for k in range(1,len(grid)): val=val+(np.diag(N12[k]).real+np.diag(N12[k-1]).real)/2*dsg/2/(2*j**.5); lm[k]=.5*np.log(val)
    Dm=[np.diag(np.exp(-lm[k]))@N12[k]@np.diag(np.exp(-lm[k]))/(2*j**.5) for k in range(len(grid))]
    Tp=[That[k]@np.diag(np.exp(-lm[k])) for k in range(len(grid))]
    if rev: Tp=Tp[::-1]
    HA=H(A,lam); E0=np.linalg.eigvalsh(H(np.zeros(n),lam))[0]; e,v=np.linalg.eigh(HA); psi=v[:,0]
    Ud=np.eye(dim) if bare else la.expm(lam*dressing(A)); ph=Ud.conj().T@psi; Ht=Ud.conj().T@HA@Ud
    qx=np.array([np.sum(qd[x]*abs(ph)**2) for x in range(n)]); q0=np.array([np.sum(qd[x]*abs(psi)**2) for x in range(n)])
    J0=4/U; kap=4*(l/U-(1-np.exp(-l*U))/U**2); K1=lam**2*kap/(2*l)
    Dw=words(A,lam,l); dd=[Ud.conj().T@(2/(lam*kap)*Dw[x])@Ud for x in range(n)]
    cm=lambda S,X: S@X-(S.T@X.T).T   # S sparse real: X S = (S^T X^T)^T
    def gen(X,k):
        o=np.zeros_like(X)
        for x in range(n):
            for y in range(n):
                if abs(Dm[k][x,y])>1e-15: o-=.25*Dm[k][x,y]*(cm(Sm[y],cm(Sp[x],X))+cm(Sp[x],cm(Sm[y],X)))
        return o
    # predual: rho evolves by the adjoint of G; G^dagger has the same form with Dm_xy (S^-_y,S^+_x): self-adjoint w.r.t. trace pairing
    ac=lambda S,X: .5*(S@X+(S.T@X.T).T)
    def rhs(st,k):
        rho,G,F=st; dr=gen(rho,k); M=[ac(Sp[y],rho) for y in range(n)]
        dG=[gen(G[x],k)+sum(np.conj(Tp[k][x,y])*M[y] for y in range(n)) for x in range(n)]
        B=np.array([[np.sum(Sm[x].multiply(G[y].T)) for y in range(n)] for x in range(n)])   # E[dw_x conj f_y]/dt
        Q=Tp[k]@B; return dr,dG,Q+Q.conj().T+.5*Tp[k]@np.linalg.inv(Dm[k])@Tp[k].conj().T
    st=(np.outer(ph,ph.conj()),[np.zeros((dim,dim),complex) for _ in range(n)],np.zeros((n,n),complex))
    ad=lambda s1,s2,h:(s1[0]+h*s2[0],[g+h*d for g,d in zip(s1[1],s2[1])],s1[2]+h*s2[2]); trD=0
    for m in range(steps):
        k=2*steps-2*m; k1=rhs(st,k); k2=rhs(ad(st,k1,dsg/2),k-1); k3=rhs(ad(st,k2,dsg/2),k-1); k4=rhs(ad(st,k3,dsg),k-2)
        for kk,wt in ((k1,1),(k2,2),(k3,2),(k4,1)): st=ad(st,kk,dsg*wt/6)
        trD+=dsg/6*np.trace(Dm[k]+4*Dm[k-1]+Dm[k-2]).real
    rho,G,F=st; tr=lambda X,Y: np.sum(X*Y.T)
    mainS=2*np.real(sum(D[x,y]*tr(Sm[y].toarray(),G[x]) for x in range(n) for y in range(n)))
    Rt=2*np.real(sum(D[x,y]*tr(dd[y]-Sm[y].toarray(),G[x]) for x in range(n) for y in range(n)))
    fDf=np.trace(D@F).real; Efin=tr(Ht,rho).real
    f=np.array([np.exp(-2*lm[k]) for k in range(len(grid))]); ee=(1-qx)@(f*W[None,:]).T
    simp=lambda g: dsg/6*sum(g[2*i]+4*g[2*i+1]+g[2*i+2] for i in range(steps))
    form=.5*simp(ee)-(j**.5/4)*simp(np.array([np.trace(N).real for N in N12])); Y=1-(1-s)**.5; sW=W.sum()
    # local norm of the outer part of dd
    return dict(EA=e[0]-E0, slack=(Efin-E0-K1*(mainS+Rt-fDf))/K1, ident=mainS-fDf-form, R=Rt/(Y*sW), mainS=mainS/(Y*sW), fDf=fDf/(Y*sW),
      dist=(Efin-e[0])/(lam**2*J0/2*(j/2)*trD), distabs=(Efin-e[0])/(lam**2*J0/2*trD), q=max(qx)/lam**2, q0=max(q0)/lam**2, sW=sW, K1=K1)
def Wmax(A,wt): # largest multiple of the profile wt below D
    ch=np.linalg.eigvalsh(np.diag(wt**-.5)@lap(A)@np.diag(wt**-.5)); return .999*max(ch[0],0)*wt
if __name__=="__main__":
    print("dims",dim,"expected memory < 250 MB")
    A1=np.array([1.3,-.4,2.0,.5]); wt=np.array([1.,.03,.2,.6])
    for lam in (.16,.08,.04,.02):
        for nm,A,w0 in (("random A, uneven W",A1,wt),("pi twist on ONE bond, flat W",np.array([0,0,0,np.pi]),np.ones(4))):
            o=run(A,lam,Wmax(A,w0)); print(f"lam={lam} {nm}:", " ".join(f"{k}={v:.3g}" for k,v in o.items()),flush=True)
    print("-- scaling of the field to zero (flux cost -> 0): errors must stay proportional to sum W")
    for de in (1,.3,.1,.03):
        o=run(A1*de,.04,Wmax(A1*de,wt)); print(f"lam=.04 A*{de}:"," ".join(f"{k}={v:.3g}" for k,v in o.items()),flush=True)
    print("-- controls")
    o=run(A1,.04,Wmax(A1,wt),rev=True); print("time reversed: ident",f"{o['ident']:.3g}")
    for lam in (.08,.04):
        o=run(A1,lam,Wmax(A1,wt),bare=True); print(f"BARE spins measured lam={lam}: disturbance/allowed {o['dist']:.3g}, R/(Y sum W) {o['R']:.3g}")
    print("RESULT done MB",mem())
