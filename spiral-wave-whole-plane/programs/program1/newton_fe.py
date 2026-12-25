# approximate Newton in the local elements: ubar on r<Rs with nodal data at Rs from the series; fixed omega, unknown s
import numpy as np, sys, os, time, resource
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *; from bg import BG; from train import newton; from kt import series2
from scipy.linalg import lu_factor, lu_solve
class NFE:
    def __init__(s,bg,MU=88,Mc=32,nb=10,h=.5,Rs=50.,D0=44,Nq=50,Nt=480,J=16):
        s.bg=bg;s.p=bg.p;s.MU=MU;s.Mc=Mc;s.nb=nb;s.h=h;s.J=int(round((Rs-1)/h));s.Rs=Rs;s.Nt=Nt;s.R=Rad(nb,h,Nq);s.D=Disk0(D0,MU,h,(D0+MU)//2+40); s.m=np.arange(MU+1); s.JJ=J
        s.rn=1+h*np.arange(s.J+1); s.cell=np.zeros((s.J+1,nb,MU+1),complex); s.nod=np.zeros((s.J+1,2,MU+1),complex); s.c0=[np.zeros(s.D.nbb(m),complex) for m in s.m]; s.s=0.
        # g0: fixed low function in cell 0: rows (m,i) with m+2i<=6, from d_theta U
        G=bg.modes(s.D.r,MU)[:,MU:]*1j*s.m; s.g0=[((s.D.Z[m]*s.D.w)@G[:,m])*np.array([1. if m+2*i<=6 else 0. for i in range(len(s.D.Z[m]))]) for m in s.m]
        nn=np.sqrt(sum((2 if m else 1)*2*np.pi*(abs(s.g0[m])**2).sum() for m in s.m)); s.g0=[g/nn for g in s.g0]
    def far(s,om):  # series for given omega, Fourier coefficients of Q_j, a_j, phase constant kept
        bg=s.bg; Q,k=bg.Q.copy(),bg.k
        for i in range(12):
            Q,o,ok=newton(Q,om,k,s.p); 
            if abs(o-om)<1e-15: break
            k+=(om-o)/bg.cg
        s.q,s.a,s.ad,_,_=series2(Q,om,k,s.p,s.JJ); s.k=k; s.om=om; s.qh=np.array([np.fft.fft(x)/len(Q) for x in s.q])[:,:min(s.MU,127)+1]
    def uf(s,r):  # far modes m>=0 and radial derivative
        a=s.a; ph=a[0]*r+a[1]*np.log(r)-sum(a[j]*r**(1-j)/(j-1) for j in range(2,len(a)))+s.bg.t0; ar=sum(a[j]*r**-float(j) for j in range(len(a)))
        g=sum(s.qh[j]*r**-float(j) for j in range(len(s.qh))); gr=sum(-j*s.qh[j]*r**(-j-1.) for j in range(len(s.qh))); m=np.arange(len(g)); E=np.exp(1j*m*ph); o=np.zeros(s.MU+1,complex);d=o.copy(); o[:len(g)]=g*E; d[:len(g)]=(gr+1j*m*ar*g)*E; return o,d
    def setend(s): u,d=s.uf(s.Rs); q=np.sqrt(s.Rs); hh=s.h/2; s.nod[s.J,0]=q*u/hh**1.5; s.nod[s.J,1]=(q*d+u/2/q)/hh**.5
    def start(s):
        hh=s.h/2;MU=s.MU; e=1e-3
        f=lambda r: s.bg.modes(np.atleast_1d(r),MU)[:,MU:]*np.sqrt(np.atleast_1d(r))[:,None]
        for j in range(s.J+1): r=s.rn[j]; s.nod[j,0]=f(r)[0]/hh**1.5; s.nod[j,1]=((f(r+e)-f(r-e))*8-(f(r+2*e)-f(r-2*e)))[0]/12/e/hh**.5
        for j in range(1,s.J+1):
            r=s.rn[j-1]+hh*(s.R.x+1); y=f(r)-s.nodal(j)[0]; # least squares of the rest in the bubbles
            B=s.R.B0[2:-2]; W=s.R.wq; s.cell[j]=np.linalg.solve((B*W)@B.T,(B*W)@y)
        f0=s.bg.modes(s.D.r,MU)[:,MU:]
        for m in s.m: y=f0[:,m]-s.nod[0,:,m]@s.D.q[m][-2:]; B=s.D.q[m][:-2]; s.c0[m]=np.linalg.lstsq((B*np.sqrt(s.D.w)).T,y*np.sqrt(s.D.w),rcond=1e-10)[0]
    def nodal(s,j): L=s.nod[j-1];R=s.nod[j]; return tuple(np.outer(B[0],L[0])+np.outer(B[1],L[1])+np.outer(B[-2],R[0])+np.outer(B[-1],R[1]) for B in(s.R.B0,s.R.B2))
    def grid(s,c): return np.fft.irfft(np.pad(c,((0,0),(0,s.Nt//2+1-c.shape[1])))*s.Nt,axis=1)
    def back(s,g): return np.fft.rfft(g,axis=1)[:,:s.Nt//2+1]/s.Nt
    def resid(s):  # returns list of row coefficients per cell, and weighted L2 norms of the full residual
        K=1/(1-1j*s.om*s.m); rows=[];nr=[]; D=s.D
        u=np.stack([np.concatenate([s.c0[m],s.nod[0,:,m]])@D.q[m] for m in s.m],1); l=np.stack([np.concatenate([s.c0[m],s.nod[0,:,m]])@D.l[m] for m in s.m],1)
        F=s.back(fnl(s.grid(u),s.grid(u*K),s.p)); F[:,:s.MU+1]+=l+1j*s.om*s.m*u; F[:,:s.MU+1]-=s.s*np.stack([s.g0[m]@D.Z[m] for m in s.m],1)
        nr.append((D.w[:,None]*np.abs(F)**2*np.where(np.arange(F.shape[1])>0,4*np.pi,2*np.pi)).sum()); rows.append([(D.Z[m]*D.w)@F[:,m] for m in s.m]); hh=s.h/2
        for j in range(1,s.J+1):
            r=(s.rn[j-1]+hh*(s.R.x+1))[:,None]; q=np.sqrt(r); n0,n2=s.nodal(j); z=n0+s.R.B0[2:-2].T@s.cell[j]; z2=n2+s.R.B2[2:-2].T@s.cell[j]
            F=s.back(q*fnl(s.grid(z/q),s.grid(z*K/q),s.p)); F[:,:s.MU+1]+=z2+(.25-s.m**2)/r**2*z+1j*s.om*s.m*z
            nr.append((s.R.wq[:,None]*np.abs(F)**2*np.where(np.arange(F.shape[1])>0,4*np.pi,2*np.pi)).sum()); rows.append((s.R.LP*s.R.wq)@F[:,:s.MU+1])
        return rows,np.sqrt(np.array(nr))
    # ---- preconditioner
    def factor(s):
        Mc=s.Mc;N=2*Mc+1;s.N=N;nb=s.nb; Nt=6*Mc+8; Nt+=Nt%2; th=2*np.pi*np.arange(Nt)/Nt; mm=np.r_[0,np.repeat(np.arange(1,Mc+1),2)]; C=np.zeros((Nt,N)); C[:,0]=1/np.sqrt(2*np.pi)
        C[:,1::2]=np.cos(np.outer(th,np.arange(1,Mc+1)))/np.sqrt(np.pi); C[:,2::2]=np.sin(np.outer(th,np.arange(1,Mc+1)))/np.sqrt(np.pi); T=np.zeros((N,N));Km=np.zeros((N,N));Km[0,0]=1
        for m in range(1,Mc+1): c,d=2*m-1,2*m; T[d,c]=-m;T[c,d]=m; z=1/(1-1j*s.om*m); Km[c,c]=Km[d,d]=z.real;Km[d,c]=-z.imag;Km[c,d]=z.imag
        s.mm=mm; W=2*np.pi/Nt
        def Nmat(r):
            G=s.bg.modes(r,48); m_=np.arange(-48,49); Ex=np.exp(1j*np.outer(m_,th)); u=np.real(G@Ex);v=np.real((G/(1-1j*s.om*m_))@Ex); nu=fu(u,v,s.p);nv=fv(u,v,s.p); s.n0.append((nu.mean(1),nv.mean(1)))
            return [W*(C.T@(nu[i][:,None]*C)+C.T@(nv[i][:,None]*C)@Km) for i in range(len(r))]
        s.n0=[]; D=s.D; NM=Nmat(D.r); s.nc=[(n,i) for n in range(N) for i in range(D.nbb(mm[n]))]; s.nr=[(n,i) for n in range(N) for i in range(D.nbb(mm[n])+1)]
        off=np.cumsum([0]+[D.nbb(m) for m in mm]); ofr=np.cumsum([0]+[D.nbb(m)+1 for m in mm]); nc=len(s.nc); H=np.zeros((len(s.nr),nc+2*N)); s.off=off;s.ofr=ofr
        for n in range(N):
            ZR=D.Z[mm[n]]*D.w
            for n2 in range(N):
                q=D.q[mm[n2]]; c=np.array([NM[i][n,n2] for i in range(len(D.r))])+s.om*T[n,n2]; B=ZR@(q*c).T
                if n==n2: B=B+ZR@D.l[mm[n2]].T
                H[ofr[n]:ofr[n+1],off[n2]:off[n2+1]]=B[:,:-2]; H[ofr[n]:ofr[n+1],nc+n2]=B[:,-2]; H[ofr[n]:ofr[n+1],nc+N+n2]=B[:,-1]
        g=s.real0(s.g0); s.fac=[]; # rows len = nc+N ; unknown: bubbles0, s, nodal(N) eliminated? use general sparse elimination: least structure -> QR-free: carry leftover rows
        # elimination by cells: unknown (bub0,s) nc+1, rows nc+N -> N-1 rows left over for the nodal unknowns
        A=np.concatenate([H[:,:nc],-g[:,None],H[:,nc:]],1); s.elim(A,nc+1)
        for j in range(1,s.J+1):
            r=s.rn[j-1]+s.h/2*(s.R.x+1); NM=Nmat(r); nr_=nb+4; H=np.zeros((s.R.nP,N,nr_,N)); LW=s.R.LP*s.R.wq
            for i in range(len(r)):
                X=NM[i]+s.om*T+np.diag((.25-mm**2)/r[i]**2); H+=np.einsum('a,b,mn->ambn',LW[:,i],s.R.B0[:,i],X)
            H+=np.einsum('ab,mn->ambn',LW@s.R.B2.T,np.eye(N)); H=H.reshape(s.R.nP*N,nr_*N); nl=(nb+2)*N
            if j==s.J:
                H=H[:,:nl]; d=s.adj(); H=np.vstack([d@H[:N],H[N:]])
            L=s.left; A=np.vstack([np.concatenate([L,np.zeros((L.shape[0],H.shape[1]-L.shape[1]))],1),H]); s.elim(A,nl)
    def adj(s):
        R=s.Rs; a=s.a; ph=a[0]*R+a[1]*np.log(R)-sum(a[j]*R**(1-j)/(j-1) for j in range(2,len(a)))+s.bg.t0; e=np.fft.fft(s.ad)/len(s.ad); d=np.zeros(s.N); d[0]=e[0].real
        for m in range(1,s.Mc+1): z=e[m]*np.exp(1j*m*ph)*np.sqrt(2); d[2*m-1]=z.real; d[2*m]=-z.imag
        s.d=d/np.linalg.norm(d); return s.d
    def elim(s,A,n):  # LU elimination (partial pivoting, rectangular) of the first n unknowns; keep leftover rows
        from scipy.linalg import solve_triangular as st
        lu,piv=lu_factor(A[:,:n],check_finite=False); pm=np.arange(A.shape[0])
        for i,q in enumerate(piv): pm[i],pm[q]=pm[q],pm[i]
        B=A[pm,n:]; U12=st(lu[:n],B[:n],lower=True,unit_diagonal=True) if B.shape[1] else B[:n]; s.left=B[n:]-lu[n:]@U12; s.fac.append((lu.astype(np.float32),pm,U12.astype(np.float32)))
    def real0(s,c): # rows of cell 0 -> real vector
        o=np.zeros(len(s.nr)); 
        for n in range(s.N):
            m=s.mm[n]; v=np.sqrt(2*np.pi)*c[m].real if n==0 else 2*np.sqrt(np.pi)*(c[m].real if n%2 else -c[m].imag); o[s.ofr[n]:s.ofr[n+1]]=v
        return o
    def tore(s,c): # (k,MU+1) complex -> (k,N) real
        o=np.zeros((c.shape[0],s.N)); o[:,0]=np.sqrt(2*np.pi)*c[:,0].real; o[:,1::2]=2*np.sqrt(np.pi)*c[:,1:s.Mc+1].real; o[:,2::2]=-2*np.sqrt(np.pi)*c[:,1:s.Mc+1].imag; return o
    def toco(s,x): o=np.zeros((x.shape[0],s.Mc+1),complex); o[:,0]=x[:,0]/np.sqrt(2*np.pi); o[:,1:]=(x[:,1::2]-1j*x[:,2::2])/2/np.sqrt(np.pi); return o
    def solve(s,rows): # solves H dx = rows ; updates returned as arrays
        from scipy.linalg import solve_triangular as st
        N=s.N;nb=s.nb; y=[]; rest=np.zeros(0)
        for j in range(0,s.J+1):
            if j==0: v=s.real0(rows[0])
            else: rr=s.tore(rows[j]); v=rr.ravel() if j<s.J else np.r_[s.d@rr[0],rr[1:].ravel()]
            lu,pm,U12=s.fac[j]; n=lu.shape[1]; t=np.r_[rest,v][pm]; z=st(lu[:n],t[:n],lower=True,unit_diagonal=True); y.append(z); rest=t[n:]-lu[n:]@z
        X=[None]*(s.J+1); nxt=np.zeros(0)
        for j in range(s.J,-1,-1):
            lu,pm,U12=s.fac[j]; n=lu.shape[1]; X[j]=st(lu[:n],y[j]-(U12@nxt[:U12.shape[1]] if U12.shape[1] else 0)); nxt=X[j][:2*N]
        dc0=[np.zeros(s.D.nbb(m),complex) for m in s.m]; ds=X[0][-1]; 
        for n in range(N):
            v=X[0][s.off[n]:s.off[n+1]]; m=s.mm[n]; dc0[m]+=v/np.sqrt(2*np.pi) if n==0 else (v if n%2 else -1j*v)/2/np.sqrt(np.pi)
        dn=np.zeros_like(s.nod); dc=np.zeros_like(s.cell)
        for j in range(1,s.J+1): x=X[j].reshape(nb+2,N); z=s.toco(x); dn[j-1,:,:s.Mc+1]=z[:2]; dc[j,:,:s.Mc+1]=z[2:]
        # high modes one by one
        for m in range(s.Mc+1,s.MU+1):
            H,ch=s.high(m); k=s.D.nbb(m); b=np.concatenate([rows[0][m]]+[rows[j][:,m] if j<s.J else rows[j][1:,m] for j in range(1,s.J+1)]); x=ch(b); dc0[m]=x[:k]
            for j in range(1,s.J+1): i=k+(j-1)*(nb+2); dn[j-1,:,m]=x[i:i+2]; dc[j,:,m]=x[i+2:i+2+nb]
        return dc0,ds,dn,dc
    def high(s,m):
        if not hasattr(s,'hf'): s.hf={}
        if m not in s.hf:
            from scipy.sparse import lil_matrix; from scipy.sparse.linalg import splu
            nb=s.nb;k=s.D.nbb(m); n=k+s.J*(nb+2); H=lil_matrix((n+1-1,n),dtype=complex); km=1/(1-1j*s.om*m); nu,nv=s.n0[0]; Dw=s.D.Z[m]*s.D.w; B=Dw@(s.D.l[m]+s.D.q[m]*(nu+nv*km+1j*s.om*m)).T; H[:k+1,:k+2]=B; row=k+1
            for j in range(1,s.J+1):
                r=s.rn[j-1]+s.h/2*(s.R.x+1); nu,nv=s.n0[j]; LW=s.R.LP*s.R.wq; B=LW@(s.R.B2+s.R.B0*(nu+nv*km+1j*s.om*m+(.25-m*m)/r**2)).T; c=k+(j-1)*(nb+2)
                if j<s.J: H[row:row+nb+2,c:c+nb+4]=B; row+=nb+2
                else: H[row:row+nb+1,c:c+nb+2]=B[1:,:nb+2]; row+=nb+1
            s.hf[m]=splu(H.tocsc())
        return None,s.hf[m].solve
    def iterate(s,n,tol=1e-12):
        for it in range(n):
            rows,nr=s.resid(); tot=np.sqrt((nr**2).sum()); p=np.sqrt(sum((np.abs(np.concatenate([x.ravel() for x in (rows[j] if j else [y for y in rows[0]])]))**2).sum() for j in range(s.J+1)))
            print('  it %d |F| %.2e projected %.2e s %.3e  worst cells'%(it,tot,p,s.s),[(int(j),float('%.1e'%nr[j])) for j in np.argsort(-nr)[:3]],flush=True)
            if it==n-1: break
            d0,ds,dn,dc=s.solve(rows); s.c0=[a-b for a,b in zip(s.c0,d0)]; s.s-=ds; s.nod-=dn; s.cell-=dc
        return nr
if __name__=="__main__":
    S=sys.argv[1]; Rs=float(sys.argv[2]); MU=int(sys.argv[3]); Mc=int(sys.argv[4]); nb=int(sys.argv[5]); its=int(sys.argv[6]); t0=time.time()
    bg=BG(S+'/sp1.npz',N=256); s=NFE(bg,MU=MU,Mc=Mc,nb=nb,Rs=Rs,J=int(sys.argv[7])); s.far(bg.om); s.setend(); s.start(); s.setend(); print('k %.12f'%s.k,'far terms |Q_j|Rs^-j',[float('%.1e'%(np.abs(q).max()*Rs**-j)) for j,q in enumerate(s.q)])
    s.factor(); print('factor time %.0f rss %.0f MB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True); s.iterate(its)
    def save(name): np.savez(name,om=s.om,k=s.k,a=np.array(s.a),qh=s.qh,t0=s.bg.t0,s=s.s,nod=s.nod,cell=s.cell,c0=np.array([np.pad(c,(0,s.D.nbb(0)-len(c))) for c in s.c0]),g0=np.array([np.pad(g,(0,s.D.nbb(0)+1-len(g))) for g in s.g0]),par=np.array([s.D0_,s.MU,s.nb,s.h,s.Rs,s.J,s.JJ]),p=np.array(s.p))
    s.D0_=s.D.D0
    if len(sys.argv)>10:   # polishing: argv[10] = prefix of the series enclosures; node data at Rs = midpoints in 110 bits
        import pickle; from flint import arb,acb,ctx; ctx.prec=110
        def setexact(ser):
            Rs=arb(s.Rs); a=[arb(x) for x,y in ser['a']]; a[0]=arb(ser['khi']); Jx=len(a)-1; N=ser['N']; ph=a[0]*Rs+a[1]*Rs.log()-sum((a[i]*Rs**(1-i)/(i-1) for i in range(2,Jx+1)),arb(0))+arb(float(s.bg.t0)); ar=sum((a[i]*Rs**(-i) for i in range(Jx+1)),arb(0)); hh=arb(s.h)/2
            for m in range(s.MU+1):
                q=[acb(complex(ser['qc'][j][N+m])) for j in range(Jx+1)]; e=(acb(0,1)*m*ph).exp(); g=sum((q[j]*Rs**(-j) for j in range(Jx+1)),acb(0)); gr=sum((q[j]*(-j)*Rs**(-j-1) for j in range(Jx+1)),acb(0)); u=g*e; d=(gr+acb(0,1)*m*ar*g)*e
                V=Rs.sqrt()*u/hh**arb(1.5); X=(Rs.sqrt()*d+u/2/Rs.sqrt())/hh**arb(.5); s.nod[s.J,0,m]=complex(float(V.real),float(V.imag)); s.nod[s.J,1,m]=complex(float(X.real),float(X.imag))
        for nm in('p','m','c'):
            z=np.load(sys.argv[8]+nm+'.npz'); s.om=float(z['om']); s.k=float(z['k']); s.a=list(z['a']); s.qh=z['qh']; s.nod=z['nod']; s.cell=z['cell']; s.c0=[z['c0'][m][:s.D.nbb(m)] for m in s.m]; s.s=float(z['s']); s.g0=[z['g0'][m][:s.D.nbb(m)+1] for m in s.m]
            setexact(pickle.load(open(sys.argv[10]+nm+'.pkl','rb'))); s.iterate(12); print(nm,'polished omega %.15f s %.9e'%(s.om,s.s)); save(sys.argv[8]+nm+'x.npz')
        sys.exit()
    o0,s0=s.om,s.s; d=1e-7
    for i in range(4):
        s.far(o0+d); s.setend(); print('omega %.15f'%(o0+d)); s.iterate(7); s1=s.s; sl=(s1-s0)/d; print('   s %.4e slope ds/domega %.5f'%(s1,sl)); o0,s0=o0+d,s1; d=-s1/sl
        if abs(d)<2e-15: break
    s.iterate(10); save(sys.argv[8]+'0.npz'); oz=s.om
    oz=1.3660379085573; s.far(oz); s.setend(); s.iterate(16); save(sys.argv[8]+'c.npz'); print('c omega %.15f s %.6e'%(s.om,s.s))
    for sg,nm in((1,'p'),(-1,'m')): s.far(oz+sg*float(sys.argv[9])); s.setend(); s.iterate(16); print(nm,'omega %.15f s %.6e'%(s.om,s.s)); save(sys.argv[8]+nm+'.npz')
    print('time %.0f'%(time.time()-t0))
