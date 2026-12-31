"""One certificate for a disc |lam-lam0-i om n|<=t in the spectral plane (core part, sources r<R1).
P(lam)=Lap+om d-lam+fu+fv K_lam, conjugated with exp(rho), rho'=eta*min(1,r-1) for r>=1, modes m=n+j, |j|<=M. x: elements; H x=(projection of P(lam0)Ex on polynomials), square: zero data at R2, constant rows of the last cell dropped.
Form: ka^2|H1 x|^2+tau_k^2|H2 x|^2-(1+e1)|(1-proj)P(lam0)Ex|^2-(1+1/e1)((1+e2)t^2|P'(lam0)Ex|^2+(1+1/e2)rem^2|Ex|^2)>0, proved cell by cell with telescoping S_j. Then (core part of the right inverse) error<=ka on the projected sources
for ALL lam in the disc. Several t at once; result: largest t that passes."""
import sys, os, time, hashlib, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fem2 import tables, test, zern
U=2.**-53; OMC=1.3660379085573; ENDS=lambda R2: np.r_[1,1.25,1.5,1.75,np.arange(2,R2+.25,.5)]
class Pot:
    def __init__(s,f): s.sha=hashlib.sha256(open(f,'rb').read()).hexdigest(); z=np.load(f); [setattr(s,k,z[k]) for k in z.files]; s.om=float(s.om); s.LP=int(s.LP)
class Core:
    def __init__(s,pot,n,M=32,eta=.3,R1=40.,R2=52.,nb=8,border=None,wphi=2.,rin=None):      # rin: no disc, cells from rin on, zero data at rin, one row a mode of the first cell dropped (function drop);          # border=(g,phi): arrays (p,L,12) of Zernike coefficients; unknowns s_i, rows wphi*<phi_i,y>
        s.pot,s.n,s.M,s.eta,s.R1,s.nb=pot,n,M,eta,R1,nb; s.nodes=pot.nodes[pot.nodes<=R2+1e-9]; s.nc=len(s.nodes)-1; s.et=np.diff(s.nodes)/2; s.j=np.arange(-M,M+1); s.m=s.j+n; s.L=len(s.j); LP=pot.LP; s.nt=nb+2
        s.x,s.w=np.polynomial.legendre.leggauss(30); s.T0,s.T1,s.T2=tables(s.x,nb); s.TS=test(s.x,s.nt); mo=np.arange(-M-LP,M+LP+1); i=mo[:,None]-s.j[None]+LP; s.idx=np.where((i<0)|(i>2*LP),2*LP+1,i); s.lo=slice(LP,LP+s.L); s.border=border; s.wphi=wphi; s.p=0 if border is None else len(border[0])
        s.c0=-1 if rin is None else int(np.flatnonzero(s.nodes<=rin+1e-9)[-1]); np_=13; s.np_=np_; s.p=0 if border is None else len(border[0]); s.wphi=wphi; s.border=border
        if rin is not None: return
        ld=88; od=np.arange(-M-ld,M+ld+1); i=od[:,None]-s.j[None]+ld; s.idd=np.where((i<0)|(i>2*ld),2*ld+1,i); s.lod=slice(ld,ld+s.L); np_=13; s.np_=np_; ss=pot.ss; s.R=np.zeros((s.L,np_,len(ss))); s.Rl=s.R*0; s.E=np.zeros((2*s.L,s.L*np_))
        for a,mm in enumerate(s.m): s.R[a],s.Rl[a],_=zern(mm,np_,ss); v,_,d=zern(mm,np_,np.ones(1)); s.E[a,a*np_:(a+1)*np_]=v[:,0]; s.E[s.L+a,a*np_:(a+1)*np_]=d[:,0]+v[:,0]/2
    def bind(s):
        """31 Dec 2026: the certificate refuses another omega, another list of cells, tables of potentials that do not fit together at the ends of the cells"""
        P=s.pot; e=[]; q=s.nodes
        if P.om!=OMC: e.append("omega=%.13f is not %.13f"%(P.om,OMC))
        if len(q)!=len(ENDS(q[-1])) or np.abs(q-ENDS(q[-1])).max()>0 or len(s.et)!=s.nc or abs(2*s.et.sum()-(q[-1]-1))>1e-12: e.append("the list of cells has a hole")
        V=np.polynomial.legendre.legvander(np.r_[-1.,1.],29); x,w=np.polynomial.legendre.leggauss(30); T=V@((np.polynomial.legendre.legvander(x,29)*w[:,None]).T*((2*np.arange(30)+1)/2)[:,None]); jump=max(np.abs(T[1]@z[c]-T[0]@z[c+1]).sum() for z in (P.p,P.q) for c in range(s.nc-1))
        if jump>1e-4 or len(P.p)<s.nc or len(P.p)!=len(P.nodes)-1: e.append("the potentials of neighbouring cells do not fit together (%.1e)"%jump)
        if s.c0>=0 and q[s.c0+1]>s.n/4.9-5.3: e.append("the core starts outside the region of the energy part")
        if e: raise SystemExit("REFUSED: "+"; ".join(e))
        s.bound=True; return "BIND potentials %s omega %.13f cells %d of [1,%.2f] list %s"%(P.sha[:16],P.om,s.nc,q[-1],hashlib.sha256(" ".join("%.6f"%a for a in q).encode()).hexdigest()[:16])
    def cell(s,c,l0):
        P,om,L,nb=s.pot,s.pot.om,s.L,s.nb; et=s.et[c]; r=s.nodes[c]+et*(1+s.x); r1=s.eta*np.minimum(1,r-1); r2=s.eta if s.nodes[c]<2-1e-9 else 0.; sc=np.r_[1,et,np.ones(nb),1,et]; t0=s.T0*sc; tt=s.T2*sc/et**2+2*r1[:,None]*s.T1*sc/et; K=1/(1+l0-1j*om*s.j); z=np.zeros((30,1))
        A=np.c_[P.p[c],z][:,s.idx]; Q=np.c_[P.q[c],z][:,s.idx]; A=A+Q*K; B=Q*K**2; dg=(.25-s.m**2)/r[:,None]**2+(r1**2+r2)[:,None]+1j*om*s.j-l0; k=np.arange(L); A[:,s.lo.start+k,k]+=dg; B[:,s.lo.start+k,k]+=1; Al=A[:,s.lo]; wt=s.w*et; D=(nb+4)*L
        H=np.einsum("ni,ib,iac->nabc",s.TS*s.w*np.sqrt(et),t0,Al,optimize=True); H[:,k,:,k]+=np.einsum("ni,ib->nb",s.TS*s.w*np.sqrt(et),tt)[None]; H=H.reshape(s.nt*L,D)
        t00=np.einsum("i,ib,id->ibd",wt,t0,t0).reshape(30,-1); f=lambda C: (t00.T@C.reshape(30,-1)).reshape(nb+4,nb+4,L,L).transpose(0,2,1,3)
        G=f(np.conj(np.swapaxes(A,1,2))@A); s.hd=np.einsum('bcbc->bc',G).real.ravel()+np.repeat(np.einsum('i,ib,ib->b',wt,tt,tt),L); X=(np.einsum("i,ib,id->ibd",wt,tt,t0).reshape(30,-1).T@Al.reshape(30,-1)).reshape(nb+4,nb+4,L,L).transpose(0,2,1,3); G=G+X; G=G+np.conj(X.transpose(2,3,0,1)); G=G.reshape(D,D)+np.kron(np.einsum("i,ib,id->bd",wt,tt,tt),np.eye(L))
        T1=f(np.conj(np.swapaxes(B,1,2))@B).reshape(D,D); g1=(t0*wt[:,None]).T@t0; return G,H,T1,np.kron(g1,np.eye(L))
    def disc(s,l0):
        assert np.abs(s.m).max()+2*(s.np_-1)+88<=2*len(s.pot.ss)-1        # Gauss rule exact for all polynomials that occur
        P,om,L,np_=s.pot,s.pot.om,s.L,s.np_; K=1/(1+l0-1j*om*s.j); ns=len(P.ss); z=np.zeros((ns,1)); A=np.c_[P.pd,z][:,s.idd]; Q=np.c_[P.qd,z][:,s.idd]; A=A+Q*K; B=Q*K**2; k=np.arange(L); A[:,s.lod.start+k,k]+=1j*om*s.j-l0; B[:,s.lod.start+k,k]+=1; Al=A[:,s.lod]; w=P.ws; R,Rl=s.R,s.Rl; D=L*np_
        H=np.einsum("i,ani,iac,cbi->ancb",w,R[:,:np_-1],Al,R,optimize=True); H[k,:,k]+=np.einsum("i,ani,abi->anb",w,R[:,:np_-1],Rl); H=H.reshape(L*(np_-1),D)
        f=lambda C: np.einsum("i,iac,ani,cbi->ancb",w,C,R,R,optimize=True)
        G=f(np.conj(np.swapaxes(A,1,2))@A); hd=np.einsum('anan->an',G).real+np.einsum('i,ani,ani->an',w,Rl,Rl); X=np.einsum("i,ani,iac,cbi->ancb",w,Rl,Al,R,optimize=True); G=G+X+np.conj(X.transpose(2,3,0,1)); G[k,:,k]+=np.einsum("i,ani,abi->anb",w,Rl,Rl); T1=f(np.conj(np.swapaxes(B,1,2))@B); Gz=np.zeros((L,np_,L,np_)); Gz[k,:,k]+=np.einsum("i,ani,abi->anb",w,R,R)
        G,T1,Gz=[q.reshape(D,D) for q in (G,T1,Gz)]; p=s.p
        if p:
            g=s.border[0].reshape(p,-1).T; ph=np.zeros((p,L,np_),complex); ph[:,:,:np_-1]=s.border[1]; ph=s.wphi*ph.reshape(p,-1).conj(); D+=p; pad=lambda q: np.block([[q,np.zeros((len(q),p))],[np.zeros((p,len(q))),np.zeros((p,p))]]); T1,Gz=pad(T1),pad(Gz)
            Gs=np.r_[ph,np.zeros((p,p))].T if 0 else np.c_[ph,np.zeros((p,p))]; G=np.block([[G,-H.conj().T@g],[-g.conj().T@H,g.conj().T@g]])+Gs.conj().T@Gs; H=np.r_[np.c_[H,-g],Gs]; hd=np.r_[hd.ravel()+(np.abs(ph)**2).sum(0),(np.abs(g)**2).sum(0)]
        rest=np.array([a*np_+i for a in range(L) for i in range(2,np_)]+list(range(L*np_,L*np_+p))); piv=np.array([a*np_+i for a in range(L) for i in range(2)]); iE=np.linalg.inv(s.E[:,piv]); X=np.zeros((D,D)); X[rest,np.arange(len(rest))]=1; Ex=np.c_[s.E,np.zeros((2*L,p))]; X[piv,:len(rest)]=-iE@Ex[:,rest]; X[piv,len(rest):]=iE; s.hd=((np.sqrt(hd.ravel())@np.abs(X))**2); s.Xt=X
        return [X.T@q@X for q in (G,)]+[H@X]+[X.T@q@X for q in (T1,Gz)]
    def drop(s,c,H,l0):                                    # first cell without disc: the unit row vector d_a (one for each mode) that is left out: orthogonal to the images of the bubbles, least effort (last left singular vector on the data at the right end: the solution that decays inwards)
        L,nb=s.L,s.nb; Hd=np.zeros((L,H.shape[1]),complex); X=H.reshape(s.nt,L,nb+2,L)
        for a in range(L):
            B=X[:,a,:,a]; q=np.linalg.qr(B[:,:nb],mode="complete")[0][:,nb:]; d=q@np.linalg.svd(q.conj().T@B[:,nb:])[0][:,1]; d/=np.linalg.norm(d); Hd[a]=d.conj()@H.reshape(s.nt,L,-1)[:,a]
        return Hd.conj().T@Hd
    def run(s,l0,ts,ka2=.7,e1=3.,tau2=300.,extra=2e-5,verbose=False,swt=0.):
        """swt>0 (with borders): the form also contains -swt^2|s|^2, so |s|<=sqrt(ka2)/swt times the source. ts: radii; returns list of bool. extra: bound for potential errors, background error, uncertainty of omega (operator norm)"""
        if not getattr(s,"bound",False): print(s.bind(),flush=True)
        L=s.L; ts=np.array(ts,float); seen=0; k0=np.abs(1/(1+l0-1j*s.pot.om*np.arange(-400,401))).max(); rem=np.where(ts*k0<.9,ts**2*10.9*k0**3/np.maximum(1-ts*k0,.1),9e9)+extra; e2=np.clip(1.1*rem/np.maximum(ts,1e-9)/11.,.03,3.); alive=np.ones(len(ts),bool); S=[None]*len(ts); fail=[None]*len(ts); e1_=e1
        for c in range(s.c0,s.nc):
            seen+=1; G,H,T1,Gz=s.disc(l0) if c<0 else s.cell(c,l0); hd=s.hd
            if c<0 and s.p and swt: q=np.arange((s.np_-2)*L,(s.np_-2)*L+s.p); G=G.copy(); G[q,q]+=swt**2/(1+e1)      # the unknowns s keep their place in the reduced coordinates of the disc
            e1=.15 if s.c0>=0 and c<=s.c0+3 else e1_                 # the split |a+b|^2<=(1+e1)|a|^2+(1+1/e1)|b|^2 may differ from cell to cell
            nl=0 if c<0 else 2*L; ne=(s.np_-2)*L+s.p if c<0 else (s.nb+2)*L; k2=ka2; HH=None
            if c==s.nc-1: D=ne; H=H[L:,:D]; G,T1,Gz,hd=G[:D,:D],T1[:D,:D],Gz[:D,:D],hd[:D]                # zero data at R2, constant rows dropped (they stay in the unprojected part)
            if c==s.c0 and c>=0: cut=slice(2*L,None); G,T1,Gz,H,hd,ne=G[cut,cut],T1[cut,cut],Gz[cut,cut],H[:,cut],hd[cut],ne-2*L; nl=0
            HH=H.conj().T@H
            if c==s.c0 and c>=0: HH=HH-s.drop(c,H,l0)
            if c>=0 and s.nodes[c]>=s.R1-1e-9: k2=min(ka2*4.**(int(round((s.nodes[c]-s.R1)/.5))+1),tau2)
            for q in range(len(ts)):
                if not alive[q]: continue
                t=ts[q]; F=(k2+1+e1)*HH-(1+e1)*G-(1+1/e1)*((1+e2[q])*t*t*T1+(1+1/e2[q])*rem[q]**2*Gz); F=.5*(F+F.conj().T)
                if nl: F[:nl,:nl]+=S[q]
                n=len(F); dg=np.abs(np.diag(F).real)+1e-300; d=1/np.sqrt(dg); err=4e-14*(((k2+2*(1+e1))*2*hd+(1+1/e1)*((1+e2[q])*t*t*np.abs(np.diag(T1))+(1+1/e2[q])*rem[q]**2*np.abs(np.diag(Gz))))@(d*d))+8*(n+3)*U*n*1.1
                try:
                    if err>.3: raise np.linalg.LinAlgError
                    B=F*d[:,None]*d[None]
                    if ne<n:
                        C=np.linalg.cholesky(B[:ne,:ne]); Y=np.linalg.solve(C,B[:ne,ne:]); Sn=B[ne:,ne:]-Y.conj().T@Y; Sn=.5*(Sn+Sn.conj().T)-(60*err+1e-10)*np.eye(n-ne); B[ne:,ne:]-=Sn; S[q]=Sn/d[ne:,None]/d[None,ne:]; S[q]=.5*(S[q]+S[q].conj().T)
                    B[np.arange(n),np.arange(n)]-=err; np.linalg.cholesky(B)
                except np.linalg.LinAlgError: alive[q]=False; fail[q]=(c,round(float(s.nodes[max(c,0)]),2),err)
            if verbose and c%30==0: print("   cell",c,"alive",alive,"err %.1e"%err,flush=True)
            if not alive.any(): break
        else: assert seen==s.nc-s.c0,"cells left out"
        return alive,fail
def smatrix(co,l0,vec=False,tmp=None):
    """approximate S(lam): P y=sum s_i g_i, <phi_i,y>=c_i, s=S c. Orthogonal elimination from the disc outwards. Returns S and the norms |P E x-sum s g| (complete, not projected) and |phi x-c| for the p unit vectors c."""
    L,p=co.L,co.p; st=[]; Gs=[]; C=rh=None
    for c in range(-1,co.nc):
        G,H,_,_=co.disc(l0) if c<0 else co.cell(c,l0)
        if c<0: ne=(co.np_-2)*L+p; A=H; b=np.zeros((len(H),p),complex); b[-p:]=co.wphi*np.eye(p); H0=H
        else: ne=(co.nb+2)*L; A=np.zeros((L+len(H),H.shape[1]),complex); A[:L,:2*L]=C; A[L:]=H; b=np.zeros((len(A),p),complex); b[:L]=rh
        if c==co.nc-1: A=np.r_[A[:L],A[2*L:]][:,:ne]; b=np.r_[b[:L],b[2*L:]]; x=np.linalg.solve(A,b); G=G[:ne,:ne]; X=[x]; e=np.einsum("ap,ab,bp->p",x.conj(),G,x).real; break
        sc=1/np.linalg.norm(A[:,:ne],axis=0); q,r=np.linalg.qr(A[:,:ne]*sc,mode="complete"); r=r[:ne]; qA=q.conj().T@A[:,ne:]; qb=q.conj().T@b; st.append((sc[:,None]*np.linalg.solve(r,qA[:ne]),sc[:,None]*np.linalg.solve(r,qb[:ne]),None if vec else G))
        if tmp: np.savez("%s.w%02d.npz"%(tmp,c+1),W=st[-1][0],w=st[-1][1]); st[-1]=None
        C,rh=qA[ne:],qb[ne:]; q,r=np.linalg.qr(C.conj().T); C,rh=1e3*q.conj().T,1e3*np.linalg.solve(r.conj().T,rh)     # orthonormal constraint rows, heavy
    y=x[:2*L]; res=e; X=[x]
    for c in range(len(st)-1,-1,-1):
        W,w0,G=st[c] if not tmp else (lambda q: (q["W"],q["w"],None))(np.load("%s.w%02d.npz"%(tmp,c))); xi=w0-W@y; full=np.r_[xi,y]; X.append(full)
        if vec: e=0.; S=xi[-p:] if c==0 else None; dphi=np.abs(H0[-p:]@full/co.wphi-np.eye(p)).max() if c==0 else 0.; y=full[:2*L]
        elif c==0:
            e=np.einsum("ap,ab,bp->p",full.conj(),G,full).real-np.array([np.linalg.norm(H0[-p:]@full[:,i])**2 for i in range(p)]); S=xi[-p:]; dphi=np.abs(H0[-p:]@full/co.wphi-np.eye(p)).max()
        else: e=np.einsum("ap,ab,bp->p",full.conj(),G,full).real; y=full[:2*L]
        res=res+e
    return (S,np.sqrt(np.abs(res)),dphi,X[::-1]) if vec else (S,np.sqrt(np.abs(res)),dphi)      # X: coefficients on the disc (reduced coordinates, with s), then on the cells
def residual(co,l0,X):
    """|P E x-sum s g| of the solutions of smatrix(..,vec=True), evaluated at the Gauss nodes (no cancellation between large squares); X[0]: disc in reduced coordinates, X[c+1]: cell c"""
    P,om,L=co.pot,co.pot.om,co.L; K=1/(1+l0-1j*om*co.j); k=np.arange(L); tot=0.
    y=co.Xt@X[0]; p=co.p; d,sv=y[:L*co.np_].reshape(L,co.np_,-1),y[L*co.np_:]; z=np.zeros((len(P.ss),1)); A=np.c_[P.pd,z][:,co.idd]+np.c_[P.qd,z][:,co.idd]*K; A[:,co.lod.start+k,k]+=1j*om*co.j-l0; u=np.einsum("ani,anp->iap",co.R,d); v=np.einsum("ioa,iap->iop",A,u,optimize=True); v[:,co.lod]+=np.einsum("ani,anp->iap",co.Rl,d); g=co.border[0].reshape(p,L,co.np_-1); v[:,co.lod]-=np.einsum("ani,qan,qp->iap",co.R[:,:co.np_-1],g,sv,optimize=True); tot=np.einsum("i,iop->p",P.ws,np.abs(v)**2)
    for c in range(co.nc):
        nb=co.nb; et=co.et[c]; r=co.nodes[c]+et*(1+co.x); r1=co.eta*np.minimum(1,r-1); r2=co.eta if co.nodes[c]<2-1e-9 else 0.; sc=np.r_[1,et,np.ones(nb),1,et]; t0=co.T0*sc; tt=co.T2*sc/et**2+2*r1[:,None]*co.T1*sc/et; z=np.zeros((30,1)); A=np.c_[P.p[c],z][:,co.idx]+np.c_[P.q[c],z][:,co.idx]*K; A[:,co.lo.start+k,k]+=(.25-co.m**2)/r[:,None]**2+(r1**2+r2)[:,None]+1j*om*co.j-l0; x=X[c+1]; b=x.shape[0]//L; x=x.reshape(b,L,-1); u=np.einsum("ib,bap->iap",t0[:,:b],x); v=np.einsum("ioa,iap->iop",A,u,optimize=True); v[:,co.lo]+=np.einsum("ib,bap->iap",tt[:,:b],x); tot=tot+np.einsum("i,iop->p",co.w*et,np.abs(v)**2)
    return np.sqrt(tot)
def borders(f,n):
    z=np.load(f); k=['a0'] if n==0 else ['a1','a2']; o=[]
    for t in ('g_','phi_'): A=np.array([z[t+a].ravel() for a in k]).T; q,r=np.linalg.qr(A); o.append(q.T.reshape(len(k),-1,12))     # orthonormal
    return o[0],o[1]
if __name__=="__main__":
    import resource; t0=time.time(); pot=Pot(sys.argv[1])
    if sys.argv[2]=="damaged":                             # must be REFUSED: another omega, a cell left out (list and tables), the tables of two cells exchanged, core of n=96 started too far out; the true case must run
        r=[]
        def tryit(name,f,n=6,rin=None):
            P=Pot(sys.argv[1]); f(P)
            try: co=Core(P,n,32,.8,36.,43.,rin=rin); q="RAN: %s"%co.run(1.+0j,[.1],ka2=.6)[0][0]
            except SystemExit as x: q=str(x)
            print("box.py:",name,"->",q,flush=True); return q
        def om1(P): P.om+=1e-3
        def hole(P): P.nodes=np.delete(P.nodes,20); P.p=np.delete(P.p,20,0); P.q=np.delete(P.q,20,0)
        def swap(P): P.p[[20,21]]=P.p[[21,20]]
        r=[tryit("omega+1e-3",om1),tryit("one cell left out",hole),tryit("tables of two cells exchanged",swap),tryit("n=96, core from r=20",lambda P:0,96,20.)]; t=tryit("true case",lambda P:0); print("RESULT box damaged: %s"%("PASS" if all(x.startswith("REFUSED") for x in r) and t=="RAN: True" else "FAIL")); sys.exit()
    pot=pot; n=int(sys.argv[2]); l0=complex(sys.argv[3]); M=int(sys.argv[4]); eta,R1,R2=map(float,sys.argv[5:8]); ts=[float(z) for z in sys.argv[8].split(",")]; co=Core(pot,n,M,eta,R1,R2); t1=time.time()
    for a in (sys.argv[9:] or ["3"]): ok,f=co.run(l0,ts,e1=float(a)); print("n",n,"lam0",l0,"M",M,"eta",eta,"R",R1,R2,"e1",a,"t",ts,ok,f,"time %.1f"%(time.time()-t1),"MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True); t1=time.time()
