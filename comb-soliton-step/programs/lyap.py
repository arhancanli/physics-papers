# Program 2 (python-flint, ball arithmetic; written separately, imports nothing from program 1). Lyapunov certificate for the LLE pulse.
# Real form v=(a,b), L=-1+J H, J=[[0,1],[-1,0]], H=D+z-V(u), V=[[3A2+B2,2AB],[2AB,A2+3B2]] (u=A+iB), D=-d dxx.
# K symmetric, finite. P=H+K, Q=-[(L+c)^T P+P(L+c)]=2(1-c)(H+K)+HJK-KJH.  Q>0 => #{eigenvalues Re>=-c} <= n_-(P).
# Even sector: P>0, so |L^{-1}|<=1/c in the P-norm: existence by contraction in the norm |v|_1^2=<(D+z0)v,v>. Everything uniform for |z-z0|<=h
# (Q,P affine in delta up to eps: checked at delta=+-h, convexity).
import sys, os, json, time, resource
import numpy as np, scipy.linalg as sl
from flint import arb, arb_mat, arb_poly, ctx, fmpq
ctx.prec=80
dq=fmpq(8,225); fq=fmpq(*[int(x) for x in os.environ.get('FQ','14/5').split('/')]); d=float(dq.p)/float(dq.q); f=float(fq.p)/float(fq.q); DA=arb(dq); FA=arb(fq)
N=int(os.environ.get('NN','150')); NU=int(os.environ.get('NU',str(2*N))); DEG=4; LIMIT=float(os.environ.get('MBMAX','280'))*1e6
def guard():
    if resource.getrusage(0).ru_maxrss>LIMIT*(1 if sys.platform=='darwin' else 1/1024): print('STOP memory',resource.getrusage(0).ru_maxrss); os._exit(3)
UP=lambda x: float(arb(x).abs_upper())*(1+1e-14)
# ---------- floating point helpers (approximations only)
def full(a): return np.concatenate([a[:0:-1],a])
def cv(a,b): c=np.convolve(full(a),full(b)); return c[len(c)//2:]
def tr(a): return a[:NU+1]
def Vm(q,rows,cols,par):
    g=lambda k: q[abs(k)] if False else np.where(abs(k)<len(q),q[np.minimum(abs(k),len(q)-1)],0.)
    i,j=np.meshgrid(rows,cols,indexing='ij'); M=g(i-j)+(1 if par==0 else -1)*g(i+j)
    if par==0: M=M*np.where(i==0,2**-.5,1.)*np.where(j==0,2**-.5,1.)
    return M
def Hf(A,B,z,par,n=N):
    k=np.arange(par,n+1); a2,b2,ab=cv(A,A),cv(B,B),cv(A,B); D=np.diag(d*k*k+z)
    return np.block([[D-Vm(3*a2+b2,k,k,par),-Vm(2*ab,k,k,par)],[-Vm(2*ab,k,k,par),D-Vm(a2+3*b2,k,k,par)]])
def JM(M): m=len(M)//2; return np.vstack([M[m:],-M[:m]])
def Ff(A,B,z):
    m=cv(A,A)+cv(B,B); k=np.arange(NU+1); a=-tr(cv(m,B))+d*k*k*B-A+z*B; a[0]+=f; return a,tr(cv(m,A))-d*k*k*A-B-z*A
sc=np.concatenate([[1.],np.full(NU,2**.5)]); sc2=np.concatenate([sc,sc])           # coefficient -> orthonormal coordinates
def solveL(A,B,z,ra,rb): L=-np.eye(2*NU+2)+JM(Hf(A,B,z,0,NU)); return np.linalg.solve(L,sc2*np.concatenate([ra,rb]))/sc2
def newton(A,B,z):
    for i in range(30):
        x=solveL(A,B,z,*Ff(A,B,z)); A,B=A-x[:NU+1],B-x[NU+1:]
        if abs(x).sum()<1e-12: return A,B
    raise SystemExit('newton')
def taylor(A,B,z):                                                               # u(z+t) to degree DEG
    a,b=[A],[B]
    for m in range(1,DEG+1):
        a.append(0*A); b.append(0*B); ra=np.zeros(NU+1); rb=np.zeros(NU+1)
        M=[sum(cv(a[i],a[j-i])+cv(b[i],b[j-i]) for i in range(j+1)) for j in range(m+1)]
        for j in range(m+1): ra-=tr(cv(M[j],b[m-j])); rb+=tr(cv(M[j],a[m-j]))
        ra+=b[m-1]; rb-=a[m-1]; x=solveL(A,B,z,ra,rb); a[m],b[m]=-x[:NU+1],-x[NU+1:]
    return a,b
# ---------- rigorous part
def P2(a): return arb_poly([arb(float(x)) for x in full(a)])                      # two sided sequence as polynomial, centre index N
def pm(*p):
    r=p[0]
    for x in p[1:]: r=r*x
    return r
def cent(p,m): return [p[m+k] for k in range(m+1)]                                # one sided coefficients, centre m
def l1(c): return UP(sum((x.abs_upper() for x in c[1:]),arb(0))*2+abs(c[0]))
def Vb(c,rows,cols,par):                                                          # list of balls -> python lists of balls
    g=lambda k: c[abs(k)] if abs(k)<len(c) else arb(0); s=arb(2).sqrt()/2; out=[]
    for i in rows:
        r=[]
        for j in cols:
            x=g(i-j)+g(i+j) if par==0 else g(i-j)-g(i+j)
            if par==0 and i==0: x=x*s
            if par==0 and j==0: x=x*s
            r.append(x)
        out.append(r)
    return out
def block(a,b,c): return arb_mat([x+y for x,y in zip(a,b)]+[x+y for x,y in zip(b,c)])
def Jl(M): r=M.tolist(); m=len(r)//2; return arb_mat(r[m:]+[[-x for x in y] for y in r[:m]])
def fl(M): return np.array([[float(x.mid()) for x in r] for r in M.tolist()])
def am(X): return arb_mat(X.shape[0],X.shape[1],[arb(float(x)) for x in X.ravel()])
def posdef(S,cd):                                                                 # S ball matrix symmetric; congruence with float X=C^{-1}
    F=fl(S); F=(F+F.T)/2; s=cd; 
    try: C=np.linalg.cholesky(F*s[:,None]*s[None,:])
    except np.linalg.LinAlgError: return -1.
    X=sl.solve_triangular(C,np.diag(s),lower=True); XA=am(np.tril(X)); G=(XA*S*XA.transpose()).tolist()
    if not np.all(np.diag(X)>0): return -1.
    return min(float((G[i][i]-sum((G[i][j].abs_upper() for j in range(len(G)) if j!=i),arb(0))).lower()) for i in range(len(G)))
def certificate(z0,h,A,B,c,quiet=True):
    """A,B floating pulse at z0 (float, exact). c=(c_even,c_odd). returns record or None"""
    a,b=taylor(A,B,z0); a=[np.float64(np.round(x*2.**60)/2.**60) for x in a]; b=[np.float64(np.round(x*2.**60)/2.**60) for x in b]
    pa=[P2(x) for x in a]; pb=[P2(x) for x in b]; m=DEG+1; Z=arb(z0); hh=arb(h)
    def pmul(X,Y):
        r=[arb_poly([])]*(len(X)+len(Y)-1)
        for i,x in enumerate(X):
            for j,y in enumerate(Y): r[i+j]=r[i+j]+x*y
        return r
    A2,B2,AB=pmul(pa,pa),pmul(pb,pb),pmul(pa,pb); I2=[x+y for x,y in zip(A2,B2)]
    # residual, D1-norm, coefficientwise in delta
    c1=[cent(x,3*NU) for x in pmul(I2,pb)]; c2=[cent(x,3*NU) for x in pmul(I2,pa)]; eta=arb(0); w=[DA*k*k+Z for k in range(3*NU+1)]
    for q in range(len(c1)):
        s=arb(0)
        for k in range(3*NU+1):
            ra=-c1[q][k]; rb=c2[q][k]
            if k<=NU and q<=DEG: xa,xb=arb(float(a[q][k])),arb(float(b[q][k])); ra+=w[k]*xb-xa; rb-=w[k]*xa+xb
            if k<=NU and 1<=q<=DEG+1: ra+=arb(float(b[q-1][k])); rb-=arb(float(a[q-1][k]))
            if k==0 and q==0: ra+=FA
            s+=(1 if k==0 else 2)*w[k]*(ra*ra+rb*rb)
        eta+=s.abs_upper().sqrt()*hh**q
    eta=UP(eta)
    a0=[sum((arb(abs(float(a[q][k])))*hh**q for q in range(m)),arb(0)) for k in range(NU+1)]; b0=[sum((arb(abs(float(b[q][k])))*hh**q for q in range(m)),arb(0)) for k in range(NU+1)]
    B1=UP(sum(((1 if k==0 else 2)*w[k]*(a0[k]**2+b0[k]**2) for k in range(NU+1)),arb(0)).sqrt()); mod=[(x*x+y*y).sqrt() for x,y in zip(a0,b0)]; B0=l1(mod)
    s2=arb(1)/Z+2*sum((1/(DA*k*k+Z) for k in range(1,2001)),arb(0))+2/(DA*2000); sS=UP(s2.sqrt())            # sup|v|<=sS |v|_1
    C2=UP(3*(arb(B1)*sS**2+2*arb(B0)*sS)); C3=UP(3*arb(sS)**2)
    V11=[cent(3*x+y,2*NU) for x,y in zip(A2,B2)]; V22=[cent(x+3*y,2*NU) for x,y in zip(A2,B2)]; V12=[cent(2*x,2*NU) for x in AB]
    rem=UP(sum((arb(max(l1(V11[q]),l1(V22[q]))+l1(V12[q]))*hh**q for q in range(2,len(V11))),arb(0)))     # delta^2.. part of the potential, operator norm
    far=lambda c: 2*sum((x.abs_upper() for x in c[N+1:]),arb(0))
    rem=UP(arb(rem)+sum((((lambda u,v: u if u>v else v)(arb(UP(far(V11[q]))),arb(UP(far(V22[q]))))+far(V12[q]))*hh**q for q in (0,1)),arb(0)))       # modes |k|>N of the potential
    V11,V12,V22=[[c[:N+1] for c in v] for v in (V11,V12,V22)]
    rtry=float(os.environ['RT']) if 'RT' in os.environ else max(400*eta,1e-9); rec=dict(z0=z0,h=h,eta=eta,sup=B0)
    for attempt in range(3):
        p0=p1=None; neg1=None; epot=UP(arb(rem)+3*(2*arb(B0)*sS*rtry+(arb(sS)*rtry)**2)); M3=UP(3*(arb(B0)+sS*arb(rtry))**2); ok=True; k0=0.
        for par in (0,1):
            cc=arb(c[par]); k=list(range(par,N+1)); T=list(range(N+1,2*N+1)); n=len(k)
            H=[]; HT=[]
            for q in (0,1):
                X=[[(-x) for x in r] for r in Vb(V11[q],k,k,par)]; Y=[[(-x) for x in r] for r in Vb(V12[q],k,k,par)]; W=[[(-x) for x in r] for r in Vb(V22[q],k,k,par)]
                for i,kk in enumerate(k): e=(w[kk] if q==0 else arb(1)); X[i][i]+=e; W[i][i]+=e
                H.append(block(X,Y,W)); neg=lambda R: [[-x for x in r] for r in R]
                HT.append(block(neg(Vb(V11[q],k,T,par)),neg(Vb(V12[q],k,T,par)),neg(Vb(V22[q],k,T,par))))
            Hf0=fl(H[0]); Hf0=(Hf0+Hf0.T)/2; D1=np.array([d*kk*kk+z0 for kk in k]*2); Lc=-(1-c[par])*np.eye(2*n)+JM(Hf0)
            Pf=sl.solve_continuous_lyapunov(Lc.T,-np.diag(2*(1-c[par])*D1)); Kf=Pf-Hf0; Kf=(Kf+Kf.T)/2; K=am(Kf); sclK=UP(max(sum(abs(Kf[i])) for i in range(2*n)))
            nK=float(np.linalg.norm(Kf,2)); nKr=UP(arb(min(sclK,nK*1.0001))) if False else sclK
            # rigorous 2-norm bound of K: row sum of |X K X^{-1}| with diagonal scaling is not needed; use Frobenius/row-sum minimum
            fro=UP(sum((arb(float(x))**2 for x in Kf.ravel()),arb(0)).sqrt()); nKr=min(sclK,fro)
            hT=float((DA*(N+1)**2+Z-hh-M3-epot).lower()); 
            if hT<=0: return None
            qT=arb(2)*(1-cc)*hT; errQ=UP((2*(1-cc)+2*nKr)*epot); errP=epot; scal=D1**-.5; ident=None; mins=[]
            KJ=Jl(K*(-1)).transpose() if False else None
            JK=Jl(K)                                                              # J K ;  K J = -(J K)^T
            for sg in (1,-1):
                Hd=H[0]+H[1]*(hh*sg); HTd=HT[0]+HT[1]*(hh*sg); X=Hd*JK; Qn=(Hd+K)*(2*(1-cc))+X+X.transpose()              # -K J H=(H J K)^T
                Qt=HTd*(2*(1-cc))+JK.transpose()*HTd                                  # -K J H_NT = (JK)^T H_NT
                # error epot: potential error E symmetric, also couples to the tail: total form error <= errQ |v|^2 on low part, 2(1-c)epot on the tail and |K|epot coupling -> put errQ on both
                S=Qn-(Qt*Qt.transpose())*(1/(qT-arb(errQ)))
                S=arb_mat([[x-(arb(errQ) if i==j else 0) for j,x in enumerate(r)] for i,r in enumerate(S.tolist())]) if float((qT-errQ).lower())>0 else None
                if S is None: ok=False; break
                v=posdef(S,scal); mins.append(v)
                if v<=0: ok=False; break
                # P: lower bound p0 D1 (even), n_-(P)<=1 (odd)
                PT=(HTd*HTd.transpose())*(1/(arb(hT)-errP)); PS=(Hd+K-PT)
                if par==0:
                    if k0==0.: ew=sl.eigh(fl(PS)*scal[:,None]*scal[None,:],eigvals_only=True); p0=float(np.floor(ew[0]*.8*2**20)/2**20); p1=float(np.ceil(max(ew[-1],1.)*1.15*2**10)/2**10); k0=p0
                    if p0<=0: ok=False; mins.append(('P',float(ew[0]))); break
                    # P-p0 D1: tail H_TT-p0 D1 >= (1-p0)(d k^2+z)-..., p1 D1-P: tail >= (p1-1) D1
                    tl=arb((1-arb(p0))*(DA*(N+1)**2+Z)-hh-M3-errP); PS0=Hd+K-(HTd*HTd.transpose())*(1/(tl-errP)); 
                    R0=arb_mat([[x-((arb(p0)*w[k[i%n]]+errP) if i==j else 0) for j,x in enumerate(r)] for i,r in enumerate(PS0.tolist())])
                    tu=(arb(p1)-1)*(DA*(N+1)**2+Z)-hh-errP; PS1=(Hd+K)*(-1)-(HTd*HTd.transpose())*(1/(tu-errP)); R1=arb_mat([[x+((arb(p1)*w[k[i%n]]-errP) if i==j else 0) for j,x in enumerate(r)] for i,r in enumerate(PS1.tolist())])
                    if float((tl-errP).lower())<=0 or float((tu-errP).lower())<=0: ok=False; break
                    v0,v1=posdef(R0,scal),posdef(R1,scal); mins+= [v0,v1]
                    if min(v0,v1)<=0: ok=False; break
                else:
                    if sg==1: ew,EV=sl.eigh(fl(PS)*scal[:,None]*scal[None,:]); wv=am(((EV[:,0]*D1**.5)*np.sqrt(abs(ew[0])+1.))[:,None]); rk=wv*wv.transpose(); neg1=ew[:2]
                    R0=PS+rk; R0=arb_mat([[x-(errP if i==j else 0) for j,x in enumerate(r)] for i,r in enumerate(R0.tolist())]); v0=posdef(R0,scal); mins.append(v0)
                    if v0<=0: ok=False; break
            if not quiet: print('  par',par,'c',c[par],'eps',epot,'|K|<=',nKr,'(float %.0f)'%nK,'margins',[x if isinstance(x,tuple) else round(x,4) for x in mins],'P: ',(p0,p1) if par==0 else neg1,flush=True)
            if not ok: return None
            if par==0: kap=UP((arb(p1)/arb(p0)).sqrt()/cc)
            guard(); del H,HT,K,JK,Hd,HTd,X,Qn,Qt,S,PT,PS,R0
        # contraction in the ball |v|_1<=r
        r=2*kap*eta*1.0001; good=UP(arb(kap)*(eta+C2*arb(r)**2+C3*arb(r)**3))<=r and UP(arb(kap)*(2*C2*arb(r)+3*C3*arb(r)**2))<1
        if good and r<=rtry:
            Rm=min(rtry,float((1/(2*arb(kap)*C2*1.05)).lower())); rec.update(r=r,kap=kap,R=Rm,c=list(c),p0=p0,p1=p1,supr=UP(arb(sS)*r)); rec['a']=a; rec['b']=b; return rec
        if not quiet: print('   contraction',good,'r',r,'rtry',rtry,'kap',kap,'eta',eta,'C2',C2)
        if good and r>rtry: rtry=r*1.5; continue
        return None
    return None
def pulse(z):
    x=2*np.pi*np.arange(4*NU+4)/(4*NU+4); x=np.where(x>np.pi,x-2*np.pi,x); r=np.roots([1,-2*z,1+z*z,-f*f]); r=min(t.real for t in r if abs(t.imag)<1e-9); g=f/(1+1j*(z-r))
    u=np.fft.fft(g+np.sqrt(2*z)*np.exp(1j*np.arccos(min(1,np.sqrt(8*z)/(np.pi*f))))/np.cosh(x*np.sqrt(z/d)))/(4*NU+4); u=(u[:NU+1]); return newton(u.real,u.imag,z)
if __name__=='__main__':
    z=float(sys.argv[1]); ce,co=float(sys.argv[2]),float(sys.argv[3]); t=time.time(); A,B=pulse(z)
    for h in [float(x) for x in sys.argv[4].split(',')]:
        o=certificate(z,h,A,B,(ce,co),quiet=False); print('z',z,'h',h,None if o is None else {k:v for k,v in o.items() if k not in 'ab'},'%.1fs MB %.0f'%(time.time()-t,resource.getrusage(0).ru_maxrss/1e6),flush=True); t=time.time()
