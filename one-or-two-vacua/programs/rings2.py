# Exact rings once more, written apart from rings.py (floating point): occupation numbers plus one reference field for even rings, charges c_i in {0,1} for odd rings.
# Part 1: rings of 8 to 12 links: eigenvalue of J, mean field between the two lowest levels, splitting, gap; controls. Part 2: rings of 20 and 21 links with a = 1.75/m and g = m/25, so L = 35/m: inside the range of Proposition 1.
import numpy as np, itertools
def sea(N,a,ph,m=1.):                        # free staggered sea of the fibre phi: energy E_f, field energy a<sum Phi^2>+L|Omega'|^2
    L=N*a; p=(2*np.pi*np.arange(N//2)+ph)/L
    pp=(2*np.pi*np.arange(N)+ph)/L; th=np.arctan2(np.sin(pp*a)/a,m); w=np.hypot(m,np.sin(pp*a)/a)
    Ef=m*N/2-w[:N//2].sum(); S0=(( (np.cos(pp*a)*m/w**2)**2)[:N//2]).sum()/(4*L); V=S0
    for j in range(1,N):
        k=2*np.pi*j/L; kh=2/a*np.sin(k*a/2); V+=(np.sin((np.roll(th,-j)-th)[:N//2]/2)**2).sum()/(L*kh*kh)
    rho=.5*(1-np.cos(th[:N//2]).mean()); return Ef, V+L*rho*rho/4
def Estar(N,a,g,m=1.):
    v=[(lambda q:q[0]+g*g/2*q[1])(sea(N,a,f,m)) for f in np.linspace(0,np.pi,9)]; return min(v)+g*g*N*a/8, max(v)+g*g*N*a/8
class Even:
    def __init__(s,N,a,g,m,lev,bg=.5):
        s.N=N; s.w=1/(2*a); conf=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(N),N//2)],dtype=np.int64); conf.sort(); s.conf=conf; s.lev=np.array(lev)+bg; s.h=[]
        for n in range(N):
            b0,b1=1<<n,1<<((n+1)%N); src=np.nonzero(((conf&b0)==0)&((conf&b1)!=0))[0]; dst=np.searchsorted(conf,conf[src]^b0^b1); s.h.append((src.astype(np.int32),dst.astype(np.int32)))
        E=np.zeros(len(conf)); acc=np.zeros(len(conf)); acc2=np.zeros(len(conf)); ch=np.zeros(len(conf)); sg=[]
        for n in range(1,N+1):                # E_n - E_0 for n=1..N (=0 at n=N)
            k=n%N; nu=(conf>>k)&1; q=nu-(k%2); E=E+q; acc+=E; acc2+=E*E; ch+=abs(q)
        assert abs(E).max()==0
        s.mean=s.lev[:,None]+acc/N if N<14 else None; s.d=(g*g*a/2)*(N*s.lev[:,None]**2+2*s.lev[:,None]*acc+acc2)+m*ch; s.shape=s.d.shape; s.ch=ch
    def mv(s,x):
        x=x.reshape(s.shape); y=s.d*x
        for n,(i,j) in enumerate(s.h):
            if n: 
                for l in range(len(s.lev)): y[l][j]-=s.w*x[l][i]; y[l][i]-=s.w*x[l][j]
            else:
                for l in range(len(s.lev)-1): y[l+1][j]-=s.w*x[l][i]; y[l][i]-=s.w*x[l+1][j]
        return y.ravel()
class Odd:
    def __init__(s,N,a,g,m=1.):
        s.N=N; s.w=1/(2*a); z=np.arange(1<<N,dtype=np.int32); F=np.zeros(1<<N); n2=np.zeros(1<<N); pop=np.zeros(1<<N,dtype=np.int8)
        for j in range(N): F+=((z>>((N-1-j)%N))&1).astype(np.int8)*np.float32((-1)**j*.5)      # F_{N-1}
        f=F
        del F
        for i in range(N): c=((z>>i)&1).astype(np.int8); f=c-f; n2+=f*f; pop+=c
        del z,c,f
        n2*=g*g*a/2; n2+=m*pop; s.d=n2; s.start=np.where(pop==1,1.,0.)
    def mv(s,x):
        y=s.d*x; N=s.N
        for i in range(N-1):
            X=x.reshape(1<<(N-2-i),2,2,1<<i); Y=y.reshape(X.shape); Y[:,0,0]-=s.w*X[:,1,1]; Y[:,1,1]-=s.w*X[:,0,0]
        X=x.reshape(2,-1,2); Y=y.reshape(X.shape); Y[0,:,0]-=s.w*X[1,:,1]; Y[1,:,1]-=s.w*X[0,:,0]; return y
def lanczos(mv,v,k,all_=False):
    v=v/np.linalg.norm(v); al=[]; be=[]; u=0*v; b=0; out=[]
    for i in range(k):
        r=mv(v); u*=-b; r+=u; a_=v@r; np.multiply(v,-a_,out=u); r+=u; al.append(a_); b=np.linalg.norm(r); be.append(b); r/=b; u,v=v,r
        if i>20 and i%20==0:
            e=np.linalg.eigvalsh(np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1))[0]; out.append(e)
            if not all_ and len(out)>1 and abs(out[-1]-out[-2])<2e-10: break
    if all_: return np.linalg.eigvalsh(np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1))
    return out[-1],abs(out[-1]-out[-2]),i
def delta(N,a,g):
    L=N*a; G=g*g*L; return g**4*L/4*((1/16+(.25+.0032**.5)**2)/(2-.46*G)+4*(.0092+.067/L)/(4-.63*G)+1e-6)
ok=True
def need(n,c):
    global ok
    if not c: ok=False; print('FAIL',n)
if __name__=='__main__':
    res={}
    from scipy.sparse.linalg import LinearOperator, eigsh
    print('two lowest levels: J eigenvalue, field |<0|mean E|1>| ; splitting, gap E2-E0 (units m=1 unless given)')
    for name,N,a,g,m,bg in [(n,N,*q) for n,q in (('m/g=10',(1.,.1,1.,.5)),('m/g=2, ga=.5',(1.,.5,1.,.5)),('m/g=.2, ga=1',(1.,1.,.2,.5)),('m/g=.2, ga=.5',(1.,.5,.1,.5)),('theta=0',(1.,.5,1.,0.)),('mass -1',(1.,.5,-1.,.5)),('m=-g^2a/8',(1.,1.,-.125,.5))) for N in (8,10,12)]:
        R=Even(N,a,g,m,range(-5,5) if bg else range(-5,6),bg); M=R.d.size; ev,ve=eigsh(LinearOperator((M,M),matvec=R.mv,dtype=float),k=3,which='SA',v0=np.random.default_rng(1).random(M),tol=1e-11); o=np.argsort(ev); ev=ev[o]; ve=ve[:,o]
        # J: E_n -> -E_{n+1}: new occupation nu'_n = 1-nu_{n+1}; new E_0' = -E_1
        cf=R.conf; rot=(cf>>1)|((cf&1)<<(N-1)); nc=np.searchsorted(cf,((1<<N)-1)^rot); E1=R.lev[:,None]+(((cf>>1)&1)-1)[None,:]
        out=[]
        for i in range(2):
            x=ve[:,i].reshape(R.shape); y=np.zeros_like(x); l=np.rint(-E1-R.lev[0]).astype(int); good=(l>=0)&(l<len(R.lev)); C=np.broadcast_to(nc,l.shape); y[l[good],C[good]]=x[good]; out.append((x*y).sum())
        op=abs((ve[:,0]*R.mean.ravel()*ve[:,1]).sum()); m2=(ve[:,0]**2*R.mean.ravel()**2).sum()
        print('%-15s N=%2d J %+.4f %+.4f  field %.4f  rms field in the ground state %.4f  E1-E0 %.3e  E2-E0 %.4f'%(name,N,out[0],out[1],op,m2**.5,ev[1]-ev[0],ev[2]-ev[0]),flush=True); res[name,N]=(out[0],out[1],op,ev[1]-ev[0],ev[2]-ev[0])
    need('J = +1, -1',all(abs(v[0]-1)<1e-5 and abs(v[1]+1)<1e-5 for v in res.values()))
    for n in ('m/g=10','m/g=2, ga=.5'): need('two vacua '+n,all(res[n,N][2]>.49 for N in (8,10,12)) and res[n,12][3]<res[n,10][3]/5<res[n,8][3]/25)
    for n in ('theta=0','mass -1'): need('control '+n,all(res[n,N][2]<.01 and res[n,N][3]>.9 for N in (8,10,12)))
    for n in ('m/g=.2, ga=1','m/g=.2, ga=.5','m=-g^2a/8'): need('control '+n,res[n,12][2]<res[n,10][2]<res[n,8][2]<.4 and res[n,12][3]>.05)
    a=1.75; g=1/25.
    R=Even(20,a,g,1.,range(-3,3)); v=np.zeros(R.shape); v[3]=(R.ch==0); v[3]+=.3*(R.ch==2)
    e,err,k=lanczos(R.mv,v.ravel(),260); lo,hi=Estar(20,a,g); dl=delta(20,a,g)
    print('N=20 a=1.75 g=1/25 (L=35): E0 %.9f (last change %.0e, %d steps)  E0-E* %.3e  allowed [-%.3e, %.1e]'%(e,err,k,e-lo,dl,hi-lo),flush=True); e20=e; need('Proposition 1, 20 links',-dl-1e-9<=e-lo<=hi-lo+1e-9)
    v=np.zeros(R.shape); v[3]=v[4]=(R.ch==0); z=lanczos(R.mv,v.ravel(),140,True); z=z[z>e+.02][0]-e; G=g*g*20*a
    print('   next level: E2-E0 = %.7f = %.5f g^2 L (at least .999)'%(z,z/G),flush=True); need('next level, 20 links',.999*G<=z<=1.001*G)
    del R,v
    O=Odd(21,a,g); e,err,k=lanczos(O.mv,O.__dict__.pop('start'),260); s2=Estar(22,a,g)[0]
    c=e-(e20+s2)/2; print('N=21: cost of a charge %.7f (neighbour 22 from E*, error below %.1e); 1+g^2 a/4 = %.7f, claimed .93 .. 1.001; last change %.0e'%(c,delta(22,a,g),1+g*g*a/4,err))
    need('cost of a charge, 21 links',.93<=c<=1.001)
    print('ALL OK' if ok else 'FAILED')
