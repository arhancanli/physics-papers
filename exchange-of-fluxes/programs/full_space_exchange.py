# exchange of two fluxes around one site by four hops (stages I, II, III) with the spin operators themselves, full space of the L1 x L2 torus, 4 fluxes,
# against the prediction of Section 4.5 for free fermions. usage: python3 full_space_exchange.py L1 L2 STEPS_I STEPS_II END HX HY even|odd [TRAP_SCALE]
import numpy as np, sys, scipy.linalg as la
from full_space import *
def lowest(h,k): e,v=np.linalg.eigh(h); return v[:,:k],e[k]-e[k-1]
def pol(V,W): U,s,Vt=np.linalg.svd(V.conj().T@W); return V@(U@Vt),s.min()
L1,L2=int(sys.argv[1]),int(sys.argv[2]); ns,nt=int(sys.argv[3]),int(sys.argv[4]); end=int(sys.argv[5]); hol=(int(sys.argv[6]),int(sys.argv[7])); C=Cl(L1,L2); D=4**C.N; rng=np.random.default_rng(2)
Id=sp.identity(D,format='csr'); H=(sum(C.K(b) for b in C.bonds())+sum(C.loc(n,G[5]) for n in range(C.N)))/2
W={(x,y):C.W(x,y) for x in range(L1) for y in range(L2)}; hx,hy=C.hol(); ps=parity_sign(C)
r0=(0,1); m=lambda x,y:(x%L1,y%L2); x0,y0=r0
p1,p2,p3,p4=m(x0,y0),m(x0-1,y0),m(x0-1,y0-1),m(x0,y0-1)
bA=('y',x0,y0);bB=('x',(x0-1)%L1,y0);bC=('y',x0,(y0-1)%L2);bD=('x',x0,y0)   # p1|p2, p2|p3, p3|p4, p4|p1
kind=sys.argv[8] if len(sys.argv)>8 else 'even'
seqs={'even':[(p3,p4,bC),(p1,p2,bA),(p2,p3,bB),(p4,p1,bD)],'odd':[(p2,p3,bB),(p3,p4,bC),(p1,p2,bA),(p4,p1,bD)]}
init={'even':[p1,p3],'odd':[p1,p2]}[kind]
rest=[(0,y0+1),(1%L1,y0+1)] if L2==3 else [(0,y0+1),(1,y0+1)] ; rest=[m(*r) for r in rest]
F=np.ones((L1,L2)); 
for p in init+rest: F[p]=-1
sc=float(sys.argv[9]) if len(sys.argv)>9 else 1.0
print("trap scale",sc,"path",kind,"fluxes",init+rest,"holonomies",hol)
u=u_for(C,F,*hol)
seq=seqs[kind]

etaop={('x',0):('e','R'),('x',1):('f','L'),('y',0):('d','U'),('y',1):('c','D')}
def Aop(b,end): # one-site operator: the factor of the bond term at the chosen end
    k,x,y=b; n=C.I(x,y) if end==0 else (C.I(x+1,y) if k=='x' else C.I(x,y+1))
    M={('x',0):(G[1]-1j*G[1]@G[5])/r2,('x',1):(G[2]+1j*G[2]@G[5])/r2,('y',0):G[3],('y',1):1j*G[4]@G[5]}[k,end]; return C.loc(n,M)
# --- many body
Fc=F.copy(); state=None; mg=9; mo=1
for p,q,b in seq:
    # sector of the hop: all W except p,q, product W_pW_q=-1. holonomy operators that cross b are avoided: use loops not containing b
    oth=[r for r in W if r not in (p,q)]; hxs=[C.op(*C.ulist([('x',x,y) for x in range(L1)])) for y in range(L2) if not(b[0]=='x' and b[2]==y)][0]; yy=[y for y in range(L2) if not(b[0]=='x' and b[2]==y)][0]
    hys=[C.op(*C.ulist([('y',x,y) for y in range(L2)])) for x in range(L1) if not(b[0]=='y' and b[1]==x)][0]; xx=[x for x in range(L1) if not(b[0]=='y' and b[1]==x)][0]
    uc=u; vx=np.prod([uc['x',x,yy] for x in range(L1)]); vy=np.prod([uc['y',xx,y] for y in range(L2)])
    B=sector_basis([W[r] for r in oth]+[W[p]@W[q],hxs,hys],[Fc[r] for r in oth]+[-1,vx,vy],2**C.N,D,rng,complex)
    Kb=B.conj().T@((C.K(b)/2)@B); H1=B.conj().T@(H@B)-Kb; Wp=B.conj().T@(W[p]@B); Ar=B.conj().T@(Aop(b,end)@B)
    big=40.0; trap=lambda s:big*(np.eye(len(Wp))+s*Wp)   # stages (i),(iii): u_b conserved, stay in W_p=-1 resp. +1 : large sector penalty = pure bookkeeping
    if state is None:
        e,v=np.linalg.eigh(H1+Kb+trap(1)); state=B@v[:,:2]; start=state.copy(); E_start=e[:4]
    w=B.conj().T@state; assert abs(np.linalg.norm(w)-np.sqrt(2))<1e-8,np.linalg.norm(w)
    for J in np.linspace(1,0,ns+1)[1:]: V,g=lowest(H1+J*Kb+trap(1),2); w,s=pol(V,w); mg=min(mg,g); mo=min(mo,s)
    for t in np.linspace(0,np.pi,nt+1)[1:]: V,g=lowest(H1+sc*(.25*np.cos(t)*Wp+.5*np.sin(t)*Ar),2); w,s=pol(V,w); mg=min(mg,g); mo=min(mo,s)
    for J in np.linspace(0,1,ns+1)[1:]: V,g=lowest(H1+J*Kb+trap(-1),2); w,s=pol(V,w); mg=min(mg,g); mo=min(mo,s)
    state=B@w; Fc[p]*=-1; Fc[q]*=-1; u=dict(u); u[b]*=-1
assert (Fc==F).all(); Wph=start.conj().T@state; print("many-body: levels",np.round(E_start,4),"min group gap",round(mg,4),"min step overlap",round(mo,5),"unitarity",abs(Wph@Wph.conj().T-np.eye(2)).max())
# --- free fermions
u=u_for(C,F,*hol); A0=C.Afree(u); n=len(A0)
def Aext(u,b,J,eps,g): 
    v=dict(u); v[b]=u[b]*J; A=np.zeros((n+2,n+2)); A[:n,:n]=C.Afree(v); k,x,y=b; r=C.I(x,y); r1=C.I(x+1,y) if k=='x' else C.I(x,y+1)
    vec={('x',0):{2*r+1:1/r2,2*r:-1/r2},('x',1):{2*r1:1/r2,2*r1+1:1/r2},('y',0):{2*r+1:1.},('y',1):{2*r1:1.}}[k,end]
    # link pair: b_end first. trap term (1/4)cos W_p = (1/4)cos * (W_p/u_b) * i b_r b_r'
    A[n,n+1]+=eps; A[n+1,n]-=eps
    for a,x_ in vec.items(): A[n,a]+=g*x_; A[a,n]-=g*x_
    return A
def low4(A,k=4): e,v=np.linalg.eigh(1j*A); o=np.argsort(abs(e)); P=np.real(v[:,o[:k]]@v[:,o[:k]].conj().T); w,U=np.linalg.eigh(P); return U[:,-k:],abs(e[o[k]])-abs(e[o[k-1]])
e,v=np.linalg.eigh(1j*A0); o=np.argsort(e); pos=[k for k in o if e[k]>0][:2]
# real basis adapted to H: for level E>0 with vector psi (h psi=E psi, h=iA): Re, Im -> gammas
Bs=[]
for k in pos: Bs+= [np.real(v[:,k])*r2,np.imag(v[:,k])*r2]
Phi=np.array(Bs).T; print("free: lowest levels",np.round(e[pos],4),"orthonormal",abs(Phi.T@Phi-np.eye(4)).max())
def total(flipT=True,useg=True,naive=False):
    uu=dict(u); w=Phi.copy(); fg=9
    for p,q,b in seq:
        we=np.vstack([w,np.zeros((2,4))])
        if naive:   # pure Theorem 1.1 transport J:1->-1 without the (-1)^{l_j}
            for J in np.linspace(1,-1,2*ns+1)[1:]: V,g=low4(Aext(uu,b,J,5.,0)); we,_=pol(V,we); fg=min(fg,g)
            uu[b]*=-1; w=we[:n]; continue
        for J in np.linspace(1,0,ns+1)[1:]: V,g=low4(Aext(uu,b,J,5.,0)); we,_=pol(V,we); fg=min(fg,g)
        # sign of eps: H has (1/4)cos(t) W_p, W_p=-1 at start, W_p = (u_b-independent sign)*u_b; u_b = i b b' with order (site r, site r'): sign irrelevant for O by symmetry b'->-b'
        for t in np.linspace(0,np.pi,nt+1)[1:]: V,g=low4(Aext(uu,b,0.,.5*sc*np.cos(t),sc*np.sin(t))); we,_=pol(V,we); fg=min(fg,g)
        uu[b]*=-1
        for J in np.linspace(0,1,ns+1)[1:]: V,g=low4(Aext(uu,b,J,5.,0)); we,_=pol(V,we); fg=min(fg,g)
        w=(-1 if flipT else 1)*we[:n]
    g=np.ones(n); s=C.I(*r0); g[2*s]=g[2*s+1]=-1
    if not useg: g[:]=1
    chk={b:uu[b]*g[2*C.I(b[1],b[2])]*g[2*(C.I(b[1]+1,b[2]) if b[0]=='x' else C.I(b[1],b[2]+1))] for b in uu}
    return Phi.T@(g[:,None]*w),chk==u,fg
sgx=np.array([[0,1],[1,0]]);sgy=np.array([[0,-1j],[1j,0]]);sgz=np.diag([1,-1]);I2=np.eye(2)
Ga=[np.kron(sgx,I2),np.kron(sgy,I2),np.kron(sgz,sgx),np.kron(sgz,sgy)]
def implement(R):
    U_,_,Vt=np.linalg.svd(R); R=U_@Vt
    if np.linalg.det(R)<0: return None
    # solve U Ga_j = (sum_i R_ij Ga_i) U linearly
    M=np.vstack([np.kron(np.eye(4),0*np.eye(4))+np.kron(Ga[j].T,np.eye(4))-np.kron(np.eye(4),sum(R[i,j]*Ga[i] for i in range(4))) for j in range(4)])
    _,s,Vh=np.linalg.svd(M); U=Vh[-1].conj().reshape(4,4).T; return U*np.sqrt(4)/np.linalg.norm(U)
def inv(U): ev=np.linalg.eigvals(U); return round(float(abs(np.angle(ev[0]/ev[1])))/np.pi,5),np.round(np.abs(U),5).tolist()
mb=inv(Wph); print("full space: |phase ratio|/pi and |matrix elements| of the 2 x 2 transport:",mb); good=None
for name,a in (("signs of Section 4.5",dict()),("without the signs (-1)^{l_j}",dict(naive=True)),("resting modes flipped",None)):
    R,ok,fg=total(**(a or {}))
    if a is None: R=R@np.diag([1,1,-1,-1])
    U=implement(R)
    if U is None: print("free fermions,",name,": determinant -1, no even operator"); d=9.
    else: d=min(max(abs(inv(U[np.ix_(ix,ix)])[0]-mb[0]),np.abs(np.array(inv(U[np.ix_(ix,ix)])[1])-np.array(mb[1])).max()) for ix in ([0,3],[1,2])); print("free fermions,",name,"| det %.4f"%np.linalg.det(R),"loop closes",ok,"gap %.3f"%fg,"| difference to the full space %.1e"%d)
    good=(d<1e-3) if good is None else good and (d>1e-2 or kind=="even")
print("RESULT full_space_exchange:","AGREES, WRONG SIGNS DO NOT" if good else "DIFFERENT")
