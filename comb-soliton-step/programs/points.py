# Program 3: ball arithmetic (python-flint acb), l1 Newton-Kantorovich + column discs for the pencil R L P - zeta R P, at single parameter points.
# Shares no line with program 1 or 2; only starting guesses near the fold (and the two end points zl, zr) are read from the data of program 1. Tables of absolute values are inflated by 1e-9.
# usage: points.py A LIST FOLDER N   (f=14/5; FOLDER contains data/ of program 1)     points.py B 56 - N   (f=34/5)     with SAVE=file.npz the approximate pulses are stored for same.py
import numpy as np, sys, time, json, resource
from flint import acb, arb, acb_mat, acb_poly, ctx, fmpq
ctx.prec=64
UPF=1+1e-9; KEEP={}
def hi(x): return float(abs(x).upper() if hasattr(abs(x),'upper') else abs(x))*(1+1e-15)
def sym(q): return np.concatenate([q[:0:-1],q])
def cvf(a,b): c=np.convolve(sym(a),sym(b)); return c[len(c)//2:]
def table(q,I,J,par):       # float table |q_{i-j}| + |q_{i+j}|, or signed values if q complex
    Q=np.concatenate([q,np.zeros(max(0,int(I.max()+J.max())+1-len(q)),q.dtype)]); X=Q[abs(I[:,None]-J[None,:])]; Y=Q[I[:,None]+J[None,:]]
    return X,Y
def Lf(u,z,d,par,I=None):
    n=len(u); k=np.arange(par,n); q1=cvf(u,u.conj()); q2=cvf(u,u)
    def T(q): 
        X,Y=table(q,k,k,par); M=X+Y if par==0 else X-Y
        if par==0: M[:,0]=X[:,0]
        return M
    l=-1-1j*z-1j*d*k*k.astype(float); a,b=T(q1),T(q2); m=len(k); M=np.zeros((2*m,2*m),complex); M[:m,:m]=2j*a+np.diag(l); M[:m,m:]=1j*b; M[m:,:m]=-1j*b.conj(); M[m:,m:]=-2j*a+np.diag(l.conj()); return M
def Ff(u,z,d,f):
    n=len(u); k=np.arange(n); r=(-1-1j*z-1j*d*k*k)*u+1j*cvf(cvf(u,u.conj()),u)[:n]; r[0]+=f; return r
def newton(u,z,d,f,it=40):
    for _ in range(it):
        r=Ff(u,z,d,f); s=np.linalg.solve(Lf(u,z,d,0),np.concatenate([r,r.conj()]))[:len(u)]; u=u-s
        if abs(s).sum()<3e-13: return u
    raise SystemExit('newton did not converge')
def A_(x): return acb(float(x.real),float(x.imag))
def amat(X):
    M=acb_mat(*X.shape)
    for i in range(X.shape[0]):
        for j in range(X.shape[1]): M[i,j]=A_(X[i,j])
    return M
def absf(M,shift=None): 
    r,c=M.nrows(),M.ncols(); return np.array([[hi(M[i,j]) for j in range(c)] for i in range(r)])
def run(name,z,u,fq,dq=fmpq(8,225),cs=(.6,.5,.4,.25,.1,.03,.01)):
    t0=time.time(); d=float(dq.p)/float(dq.q); f=float(fq.p)/float(fq.q); u=newton(u,z,d,f); N=len(u)-1; K=np.arange(N+1); Z=arb(z); D=arb(dq); F=arb(fq)
    pu=acb_poly([A_(x) for x in sym(u)]); pw=acb_poly([A_(x) for x in sym(u.conj())]); p1=pu*pw; p2=pu*pu; p3=p2*pw
    q1=[p1[2*N+k] for k in range(2*N+1)]; q2=[p2[2*N+k] for k in range(2*N+1)]; c3=[p3[3*N+k] for k in range(3*N+1)]
    lam=lambda k: acb(-1,-(Z+D*k*k)); a1=np.array([hi(x) for x in q1])*UPF; a2=np.array([hi(x) for x in q2])*UPF
    r=[acb(0,1)*c3[k]+(lam(k)*A_(u[k]) if k<=N else 0)+(F if k==0 else 0) for k in range(3*N+1)]
    om=np.where(K==0,1.,2.); l1=lambda a: (a[0]+2*a[1:].sum())*UPF; U=l1(abs(u)); qn=(2*l1(a1)+l1(a2))*UPF
    tk=np.arange(N+1,3*N+1); lt=(d*tk**2.+z)*(1-1e-12)
    def balls(par):
        k=list(range(par,N+1)); g=lambda q,i: q[i] if i<=2*N else acb(0)
        def ent(q,i,j):
            if par==0: return g(q,abs(i-j))+(g(q,i+j) if j>0 else 0)
            return g(q,abs(i-j))-g(q,i+j)
        I=acb(0,1); m=len(k); X=acb_mat(2*m,2*m)
        for a,i in enumerate(k):
            for b,j in enumerate(k):
                x=2*I*ent(q1,i,j)+(lam(i) if a==b else 0); y=I*ent(q2,i,j); X[a,b]=x; X[a,m+b]=y; X[m+a,b]=y.conjugate(); X[m+a,m+b]=x.conjugate()
        return X
    def far(par):            # abs tables: tail rows x low columns, low rows x tail columns (one half of the pair; both halves have the same abs structure)
        k=K[par:]; X1,Y1=table(a1,tk,k,par); X2,Y2=table(a2,tk,k,par)
        if par==0: Y1[:,0]=0; Y2[:,0]=0
        S1,S2=X1+Y1,X2+Y2; X1,Y1=table(a1,k,tk,par); X2,Y2=table(a2,k,tk,par); return S1,S2,X1+Y1,X2+Y2
    # existence
    L=balls(0); n=N+1; Af=np.linalg.inv(Lf(u,z,d,0)); A=amat(Af); w=np.concatenate([om,om]); colA=(w@abs(Af))*UPF
    rn=acb_mat([[x] for x in r[:n]]+[[x.conjugate()] for x in r[:n]]); Ar=absf(A*rn)[:,0]; Y=(w@Ar)*UPF+4*sum(hi(x)/t for x,t in zip(r[n:],lt))*UPF
    E=A*L
    for i in range(2*n): E[i,i]=E[i,i]-1
    E=absf(E); S1,S2,C1,C2=far(0)
    z1=(w@E)/w; low=(2*S1/lt[:,None]).sum(0)*2+(2*S2/lt[:,None]).sum(0); z1=(z1+np.concatenate([low,low])/w)*UPF
    ca,cb=colA[:n],colA[n:]; zt=max((ca@(2*C1)+cb@C2).max(),(ca@C2+cb@(2*C1)).max())/2*UPF+qn/lt[0]; Z1=max(z1.max(),zt)*UPF; nA=max((colA/w).max(),1/lt[0])*UPF
    assert Z1<1,('Z1',Z1); r0=Y/(1-Z1)*1.0001
    for _ in range(60):
        if Y+Z1*r0+nA*(2*U*r0**2+.5*r0**3)<=r0*(1-1e-9): break
        r0*=1.02
    else: raise SystemExit('no radius')
    assert Z1+nA*(4*U*r0+1.5*r0**2)<1; rho=(4*U*r0+1.5*r0**2)*UPF; M=(U+r0)**2*UPF; Zm=6*M+1; del A,E,rn
    out=dict(name=name,z=z,f=str(fq),N=N,r=float(r0),Z1=float(Z1),nA=float(nA)); ok=True
    for par in (0,1):
        if par: L=balls(1)
        Lx=Lf(u,z,d,par); ev,P=np.linalg.eig(Lx); m=len(ev); o1=om[par:]; w=np.concatenate([o1,o1]); P=P/(w@abs(P)); R=np.linalg.inv(P); PB,RB=amat(P),amat(R); pn=((w@abs(P))*UPF).max()
        T_=RB*L; del L; MM=T_*PB; del T_; cen=np.array([complex(float(MM[j,j].real.mid()),float(MM[j,j].imag.mid())) for j in range(m)]); dr=np.array([hi(MM[j,j]-A_(cen[j])) for j in range(m)]); Ma=absf(MM); Ma[np.diag_indices(m)]=dr
        EE=RB*PB; del MM,PB,RB; Ea=absf(EE); Ea[np.diag_indices(m)]=[hi(EE[j,j]-1) for j in range(m)]; del EE; e1=Ea.sum(0)*UPF; assert e1.max()<.5
        S1,S2,C1,C2=far(par); aP,aR=abs(P),abs(R); h=m//2; nR=max(1.,float((aR.sum(0)/w).max()))*UPF
        tail=2*((2*S1.sum(0)+0*S2.sum(0))@aP[:h]+S2.sum(0)@aP[h:]+S2.sum(0)@aP[:h]+(2*S1.sum(0))@aP[h:])*UPF
        rad=(Ma.sum(0)+Zm*e1+tail+(nR+1)*rho*pn)*UPF
        rs=aR.sum(0); rc=max((rs[:h]@(2*C1)+rs[h:]@C2).max(),(rs[:h]@C2+rs[h:]@(2*C1)).max())/2; tc=(rc+qn+(nR+1)*rho)*UPF; tailok=(d*(N+1)**2+z)*(1-1e-12)-6*M>tc
        done=False
        for c in cs:
            J=np.where(cen.real+rad>=-c)[0]; J=np.array([j for j in J if abs(cen[j]+1)-rad[j]<=6*M],int)
            if len(J) and ((cen.real-rad)[J].min()<=-c or (abs(cen[J]+1)+rad[J]).max()>=6*M): continue
            if any(abs(cen[a]-cen[b])<=rad[a]+rad[b] for a in J for b in J if a<b): continue
            done=True; break
        ok=ok and tailok and done; out['even' if par==0 else 'odd']=dict(c=c if done else None,crit=[[round(cen[j].real,10),round(cen[j].imag,8),float('%.2e'%rad[j])] for j in J],tail=bool(tailok),nR=round(nR,1),maxrad=float('%.1e'%rad.max()))
    ev_=out['even']['crit']; sg=[(-1 if x[0]+x[2]<0 else 1 if x[0]-x[2]>0 else 0) for x in ev_]; od=out['odd']['crit']; ok=ok and len(od)==1 and abs(od[0][0])<=od[0][2] and 0 not in sg
    out['verdict']=('STABLE' if all(s<0 for s in sg) else 'UNSTABLE:%d'%sum(s>0 for s in sg)) if ok else 'NOT DECIDED'
    print('RESULT',json.dumps(out,default=float),'%.0fs MB %.0f'%(time.time()-t0,resource.getrusage(0).ru_maxrss/1e6),flush=True); KEEP[name]=(z,u,float(r0)); return u
def guess(z,f,d,N,z1=None):
    x=2*np.pi*np.arange(4*N)/(4*N); x=np.where(x>np.pi,x-2*np.pi,x); r=np.roots([1,-2*z,1+z*z,-f*f]); r=min(t.real for t in r if abs(t.imag)<1e-9); c=min(1,np.sqrt(8*z)/(np.pi*f))
    return (np.fft.fft(f/(1+1j*(z-r))+np.sqrt(2*z)*np.exp(1j*np.arccos(c))/np.cosh(x*np.sqrt(z/d)))/(4*N))[:N+1]
def store():
    import os
    if os.environ.get('SAVE'): np.savez_compressed(os.environ['SAVE'],**{'%s_%s'%(q,n):np.array(x) for n,t in KEEP.items() for q,x in zip(('z','u','r'),t)})
if __name__=='__main__':
    dd=8/225; Q=sys.argv[2]; base=sys.argv[3]
    if sys.argv[1]=='A':
        N=int(sys.argv[4]); fq=fmpq(14,5); f=2.8; pad=lambda a: np.concatenate([a,np.zeros(N+1,complex)])[:N+1]
        qd=np.load(base+'/data/sweep_D.npz'); qe=np.load(base+'/data/sweep_E.npz'); zl=float(qd['z0'][-1]+qd['h'][-1]); zr=float(qe['z0'][0]-qe['h'][0]); arc=np.load(base+'/data/arc_fold.npz'); zz=arc['Z'][:,0]; sg=arc['sign']
        pts=[]
        for s in Q.split(','):
            if s=='zl': pts.append((s,zl,None))
            elif s=='zr': pts.append((s,zr,None))
            elif s[0] in 'su': z=float(s[1:]); I=[i for i in range(len(zz)) if (sg[i]<0)==(s[0]=='s') and sg[i]!=0]; i=min(I,key=lambda i:abs(zz[i]-z)); pts.append((s,z,pad(arc['U'][i][0])))
            else: pts.append((s,float(s),None))
        for nm,z,u in pts:
            if u is None:
                u=newton(guess(6.,f,dd,N),6.,dd,f)
                for y in np.linspace(6.,z,max(2,int(abs(z-6)/.1)+2))[1:]: u=newton(u,y,dd,f)
            run(nm,z,u,fq)
    else:
        N=int(sys.argv[4]); z=float(Q); u=newton(guess(z,6.8,dd,N),z,dd,6.8); run('B',z,u,fmpq(34,5))
    store()
