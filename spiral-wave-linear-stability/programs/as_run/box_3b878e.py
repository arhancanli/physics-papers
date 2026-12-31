"""One certificate for a disc |lam-lam0-i om n|<=t in the spectral plane (core part, sources r<R1).
P(lam)=Lap+om d-lam+fu+fv K_lam, conjugated with exp(rho), rho'=eta*min(1,r-1) for r>=1, modes m=n+j, |j|<=M. x: elements; H x=(projection of P(lam0)Ex on polynomials), square: zero data at R2, constant rows of the last cell dropped.
Form: ka^2|H1 x|^2+tau_k^2|H2 x|^2-(1+e1)|(1-proj)P(lam0)Ex|^2-(1+1/e1)((1+e2)t^2|P'(lam0)Ex|^2+(1+1/e2)rem^2|Ex|^2)>0, proved cell by cell with telescoping S_j. Then (core part of the right inverse) error<=ka on the projected sources
for ALL lam in the disc. Several t at once; result: largest t that passes."""
import sys, os, time, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fem2 import tables, test, zern
U=2.**-53
class Pot:
    def __init__(s,f): z=np.load(f); [setattr(s,k,z[k]) for k in z.files]; s.om=float(s.om); s.LP=int(s.LP)
class Core:
    def __init__(s,pot,n,M=32,eta=.3,R1=40.,R2=52.,nb=8,border=0):
        s.pot,s.n,s.M,s.eta,s.R1,s.nb=pot,n,M,eta,R1,nb; s.nodes=pot.nodes[pot.nodes<=R2+1e-9]; s.nc=len(s.nodes)-1; s.et=np.diff(s.nodes)/2; s.j=np.arange(-M,M+1); s.m=s.j+n; s.L=len(s.j); LP=pot.LP; s.nt=nb+2
        s.x,s.w=np.polynomial.legendre.leggauss(30); s.T0,s.T1,s.T2=tables(s.x,nb); s.TS=test(s.x,s.nt); mo=np.arange(-M-LP,M+LP+1); i=mo[:,None]-s.j[None]+LP; s.idx=np.where((i<0)|(i>2*LP),2*LP+1,i); s.lo=slice(LP,LP+s.L); s.border=border
        ld=88; od=np.arange(-M-ld,M+ld+1); i=od[:,None]-s.j[None]+ld; s.idd=np.where((i<0)|(i>2*ld),2*ld+1,i); s.lod=slice(ld,ld+s.L); np_=13; s.np_=np_; ss=pot.ss; s.R=np.zeros((s.L,np_,len(ss))); s.Rl=s.R*0; s.E=np.zeros((2*s.L,s.L*np_))
        for a,mm in enumerate(s.m): s.R[a],s.Rl[a],_=zern(mm,np_,ss); v,_,d=zern(mm,np_,np.ones(1)); s.E[a,a*np_:(a+1)*np_]=v[:,0]; s.E[s.L+a,a*np_:(a+1)*np_]=d[:,0]+v[:,0]/2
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
        G,T1,Gz=[q.reshape(D,D) for q in (G,T1,Gz)]
        rest=np.array([a*np_+i for a in range(L) for i in range(2,np_)]); piv=np.array([a*np_+i for a in range(L) for i in range(2)]); iE=np.linalg.inv(s.E[:,piv]); X=np.zeros((D,D)); X[rest,np.arange(len(rest))]=1; X[piv,:len(rest)]=-iE@s.E[:,rest]; X[piv,len(rest):]=iE; s.hd=((np.sqrt(hd.ravel())@np.abs(X))**2)
        return [X.T@q@X for q in (G,)]+[H@X]+[X.T@q@X for q in (T1,Gz)]
    def run(s,l0,ts,ka2=.7,e1=3.,tau2=300.,extra=2e-5,verbose=False):
        """ts: radii; returns list of bool. extra: bound for potential errors, background error, uncertainty of omega (operator norm)"""
        L=s.L; ts=np.array(ts,float); k0=np.abs(1/(1+l0-1j*s.pot.om*np.arange(-400,401))).max(); rem=np.where(ts*k0<.9,ts**2*10.9*k0**3/np.maximum(1-ts*k0,.1),9e9)+extra; e2=np.clip(1.1*rem/np.maximum(ts,1e-9)/11.,.03,3.); alive=np.ones(len(ts),bool); S=[None]*len(ts); fail=[None]*len(ts)
        for c in range(-1,s.nc):
            G,H,T1,Gz=s.disc(l0) if c<0 else s.cell(c,l0); hd=s.hd
            nl=0 if c<0 else 2*L; ne=(s.np_-2)*L if c<0 else (s.nb+2)*L; k2=ka2; HH=None
            if c==s.nc-1: D=ne; H=H[L:,:D]; G,T1,Gz,hd=G[:D,:D],T1[:D,:D],Gz[:D,:D],hd[:D]                # zero data at R2, constant rows dropped (they stay in the unprojected part)
            HH=H.conj().T@H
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
        return alive,fail
if __name__=="__main__":
    import resource; t0=time.time(); pot=Pot(sys.argv[1]); n=int(sys.argv[2]); l0=complex(sys.argv[3]); M=int(sys.argv[4]); eta,R1,R2=map(float,sys.argv[5:8]); ts=[float(z) for z in sys.argv[8].split(",")]; co=Core(pot,n,M,eta,R1,R2); t1=time.time()
    for a in (sys.argv[9:] or ["3"]): ok,f=co.run(l0,ts,e1=float(a)); print("n",n,"lam0",l0,"M",M,"eta",eta,"R",R1,R2,"e1",a,"t",ts,ok,f,"time %.1f"%(time.time()-t1),"MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True); t1=time.time()
