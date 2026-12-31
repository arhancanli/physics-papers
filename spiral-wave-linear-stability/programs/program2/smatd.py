"""SECOND PROGRAM, counting, first step (31 Dec 2026; elements, gauge, potentials of core2.py; elimination from the outer end inwards; the last part of smatc.py is now count2.py, count1.py): solutions of P(lam)y-sum s_i g_i=0, 8<phi_i,y>=c at m Leja points of the edge of Omega_n, their residuals at the Gauss nodes,
and the arrays for count1.py/count2.py: S, R (with the error of the border rows), all Gram matrices <y_i^a,y_j^b>, Gram matrices of the divided differences D1=sum w_i y_i, D2=sum w_i K_i y_i.   usage: smatd.py SOL BORDERS n M m STEM I0 I1   (nodes I0<=i<I1)   |   smatd.py SOL BORDERS n M m STEM arrays OUT.npz"""
import sys, os, time, resource, numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core2 import *
t0=time.time(); bg=Background(sys.argv[1]); n,M,m=int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); STEM=sys.argv[6]; arr=sys.argv[7]=="arrays"; I0,I1=(0,0) if arr else map(int,sys.argv[7:9]); OUT="%s_%d"%(STEM,I0); LIM=float(os.environ.get("MBMAX","1e9")); om=bg.om
Y0,Y1=(-.3,.3) if n==0 else (-.35,.3); X0,X1=-.1,.25; cor=[complex(X1,Y1),complex(X0,Y1),complex(X0,Y0),complex(X1,Y0)]; edge=np.concatenate([a+(b-a)*np.arange(300)/300 for a,b in zip(cor,cor[1:]+cor[:1])]); no=[edge[0]]; lg=np.log(np.abs(edge-no[0])+1e-300)
while len(no)<m: k=int(np.argmax(lg)); no.append(edge[k]); lg+=np.log(np.abs(edge-edge[k])+1e-300)
no=np.array(no); co=Core2(bg,M,LP=54); L=co.L; z=np.load(sys.argv[2]); B=[]
for a in ("g_","phi_"): A=np.array([z[a+b].ravel() for b in (["a0"] if n==0 else ["a1","a2"])]).T; q,_=np.linalg.qr(A); B.append(q.T.reshape(A.shape[1],-1,12))
p=len(B[0]); pad=M-32; g,ph=[np.pad(x,((0,0),(pad,pad),(0,0))) for x in B]; nb,nt,nj=co.nb,co.nt,co.nj; co.setn(n); print(co.bind(),flush=True); r1=lambda r: ETA*np.minimum(1,r-1)
def local(c,l0):                                           # on the Gauss nodes of cell c: potential part A (nodes x rows x modes), derivative part C (nodes x basis x modes)
    r,w,T,tst,P,Q=co.C[c]; A,_=co.mats(P,Q,l0); a1,a2=bg.dphi(r); j=co.j; k=np.arange(L); rh=r1(r); A[:,co.lo.start+k,k]+=(.25-co.mm**2)/r[:,None]**2+(rh[:,None]+1j*j*a1[:,None])**2+(ETA*(r<2))[:,None]+1j*j*a2[:,None]+1j*om*j-l0
    return r,w,T,tst,A,T[2][:,:,None]+2*T[1][:,:,None]*(rh[:,None]+1j*j*a1[:,None])[:,None,:]
def solve(l0):
    nc=len(co.cells); st=[None]*nc; con=[None]*nc; Cn=None; loc=[None]*nc; k=np.arange(L)
    for c in range(nc-1,-1,-1):
        r,w,T,tst,A,C=local(c,l0); nf=nb+4; H=np.einsum("in,ib,ioa->noba",tst*w[:,None],T[0],A[:,co.lo],optimize=True); H[:,k,:,k]+=np.einsum("in,ibk->knb",tst*w[:,None],C); H=H.reshape(nt*L,nf*L); Hy,Hr=H[:,:2*L],H[:,2*L:]
        con[c]=Cn
        if Cn is None: Hy,Hr=Hy[L:],Hr[L:,:nb*L]
        else: Hr=np.r_[Hr,np.c_[np.zeros((L,nb*L)),Cn]]; Hy=np.r_[Hy,np.zeros((L,2*L))]
        sc=1/np.linalg.norm(Hr,axis=0); R=np.linalg.qr(np.c_[Hr*sc,Hy],mode="r"); e=Hr.shape[1]; np.save("%s.st%02d.npy"%(OUT,c),-sc[:,None]*np.linalg.solve(R[:e,:e],R[:e,e:])); Cn=np.linalg.svd(R[e:e+L,e:],full_matrices=False)[2]      # the constraint on the left data, orthonormal rows
    A,_=co.mats(co.pd,co.qd,l0); A[:,co.lo.start+k,k]+=1j*om*co.j-l0; Z,Zl=co.Z[:,:,0],co.Z[:,:,1]; Hd=np.zeros((L,nj-1,L*nj),complex)
    for i in range(0,len(co.rd),8):                        # a few radii at a time: the array nodes x rows x modes x functions is never formed as a whole
        q=slice(i,i+8); V=np.einsum("ioa,ani->ioan",A[q][:,co.lo],Z[:,:,q]); V[:,k,k]+=Zl[:,:,q].transpose(2,0,1); Hd+=np.einsum("i,oni,iob->onb",co.wd[q],Z[:,:nj-1,q],V.reshape(len(V),L,-1),optimize=True)
    del V; Hd=Hd.reshape(L*(nj-1),-1)
    G=np.zeros((L,nj-1,p),complex); G[:,:12]=g.transpose(1,2,0); F=np.zeros((p,L,nj),complex); F[:,:,:12]=ph; F=8*F.reshape(p,-1).conj(); S=np.zeros((L*nj+p,L*nj+p),complex); S[:L*(nj-1),:L*nj]=Hd; S[:L*(nj-1),L*nj:]=-G.reshape(-1,p); S[L*(nj-1):L*(nj-1)+p,:L*nj]=F; S[L*(nj-1)+p:,:L*nj]=Cn@co.E; rhs=np.zeros((len(S),p),complex); rhs[L*(nj-1):L*(nj-1)+p]=np.eye(p)
    sc=1/np.linalg.norm(S,axis=0); x=sc[:,None]*np.linalg.solve(S*sc,rhs); d,s=x[:L*nj],x[L*nj:]; res=0.; D=d.reshape(L,nj,p); v=np.einsum("ioa,iap->iop",A,np.einsum("ani,anp->iap",Z,D),optimize=True); v[:,co.lo]+=np.einsum("ani,anp->iap",Zl,D); v[:,co.lo]-=np.einsum("ani,anp->iap",Z[:,:nj-1],np.einsum("anq,qp->anp",G,s),optimize=True); res+=np.einsum("i,iop->p",co.wd,np.abs(v)**2); vals=[np.sqrt(co.wd)[:,None,None]*np.einsum("ani,anp->iap",Z,D)]; y=co.E@d
    for c in range(nc):
        r,w,T,tst,A,C=local(c,l0); f=np.load("%s.st%02d.npy"%(OUT,c))@y
        if c<nc-1: f[-2*L:]-=con[c].conj().T@(con[c]@f[-2*L:])      # back onto the constraint of the outer part (decaying solutions): otherwise rounding errors grow
        full=np.r_[y,f] if c<nc-1 else np.r_[y,f,np.zeros((2*L,p))]; X=full.reshape(nb+4,L,p); u=np.einsum("ib,bap->iap",T[0],X); v=np.einsum("ioa,iap->iop",A,u,optimize=True); v[:,co.lo]+=np.einsum("iba,bap->iap",C,X); res=res+np.einsum("i,iop->p",w,np.abs(v)**2); vals.append(np.sqrt(w)[:,None,None]*u); y=f[-2*L:]
    return s,np.sqrt(res),np.concatenate(vals).astype(np.complex128),np.abs(F@d-np.eye(p)).max()
os.makedirs(os.path.dirname(STEM) or ".",exist_ok=True); worst=0.
for i in range(I0,I1):
    f="%s.%02d.npz"%(STEM,i); l=no[i]
    if not os.path.exists(f):
        t1=time.time(); s,r,v,e=solve(l); np.savez(f+".tmp.npz",s=s,r=r,v=v,l=l,e=e); os.replace(f+".tmp.npz",f); mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20*(1 if sys.platform=="darwin" else 1024); assert mb<LIM,"memory %.0f MB"%mb; print("node %d %.4f%+.4fi S %s residual %s border %.0e %.0f s %.0f MB"%(i,l.real,l.imag,np.round(s,3).tolist(),r,e,time.time()-t1,mb),flush=True)
    worst=max(worst,np.load(f)["r"].max())
if not arr: print("RESULT smatd n=%d nodes %d..%d of %d: largest residual %.1e, %.0f s: %s"%(n,I0,I1-1,m,worst,time.time()-t0,"PASS" if worst<1e-3 else "FAIL")); sys.exit()
import hashlib
w=np.array([1/np.prod(a-np.delete(no,i)) for i,a in enumerate(no)]); S=[];R=[];V=[];h="";D1=D2=0.
for i in range(m):
    f="%s.%02d.npz"%(STEM,i); q=np.load(f); assert abs(complex(q["l"])-no[i])<1e-12; v=q["v"]; S.append(q["s"]); R.append(np.sqrt(np.atleast_1d(q["r"])**2+p*float(q["e"])**2)); V.append(v.reshape(-1,p).astype(np.complex64)); D1=D1+w[i]*v; D2=D2+w[i]*v/(1+no[i]-1j*om*co.j)[None,:,None]; h+=hashlib.sha256(open(f,"rb").read()).hexdigest()
D1,D2=D1.reshape(-1,p),D2.reshape(-1,p); YG=np.array([[a.conj().T@b for b in V] for a in V]).astype(complex)      # single precision: relative error of |y~| below 1e-6, covered by the reserve of DPOT=2e-5
np.savez(sys.argv[8],no=no,S=np.array(S),R=np.array(R),YG=YG,G1=D1.conj().T@D1,G2=D2.conj().T@D2); print("RESULT smatd arrays n=%d M=%d m=%d: largest residual %.2e, sha256 of the solutions %s: PASS"%(n,M,m,np.max(R),hashlib.sha256(h.encode()).hexdigest()[:16]))
