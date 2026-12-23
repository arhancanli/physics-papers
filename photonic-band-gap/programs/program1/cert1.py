# PROGRAM 1 (floating point with proved error allowances). usage:
#   cert1.py NAME sym,table,range                 conditions (C1), table = file in coefficients/, (C2)
#   cert1.py NAME list w1 w2 FILE FIRST COUNT     (C3), (C4) for the cubes FIRST,...,FIRST+COUNT-1 (from 0) of a list, without division
#   cert1.py NAME list w1 w2 cube x y z h         the same for one cube, in units of 1/16384
#   cert1.py NAME cover [w1 w2 maxsec FILE]       finds a list of cubes by division and writes it to FILE
import sys,numpy as np,time,itertools
sys.path.insert(0,__file__.rsplit('/',1)[0])
from pwlib import stars,realspace,frame,amat; from structs import S,CL
from scipy.linalg import eigh,cholesky,LinAlgError,inv
U=2.0**-53
def err2(u,et,d=None,pw=1.):
    """bound for the rounding error of an entry of the 2x2 matrices: number of operations * U * sum of the absolute values of all products"""
    a=abs(u); S=np.einsum('igx,gh,jhx->ij',a,abs(et),a)+(0 if d is None else (abs(d)*pw)@abs(d).T); return (4*u.shape[1]**2+1000)*U*(S.max()+1)
class Cr:
    def __init__(s,nm,R=None,n=None):
        d=S[nm]; s.nm=nm; s.cl=dict(CL[nm]); s.R=R or s.cl['R']; s.c={}
        for name,st in stars(27):
            nn=''.join(map(str,name))
            if nn in d:
                for g,v in st.items(): s.c[g]=d[nn]*v          # integers, unit 1/10000
        s.G=np.array(list(s.c)); s.v=np.array([s.c[tuple(g)] for g in s.G])/1e4; s.emin=1/s.cl['emax']
        s.m=abs(s.G).max(); s.n=n or {'A':40,'B':64,'C':52,'N':40,'M':52}[nm]
    def sym(s):
        ok=all(s.c.get((-g[0],-g[1],-g[2]))==v for g,v in s.c.items())
        gens=[((0,1,2),(-1,-1,1)),((1,0,2),(1,1,1)),((1,2,0),(1,1,1))]
        for p,e in gens:
            for g,v in s.c.items():
                h=tuple(e[i]*g[p[i]] for i in range(3)); t=sum(g)-sum(h); ok&=(t%4==0) and s.c.get(h)==(v if (t//4)%2==0 else -v)
        return ok
    def rng(s):
        # proves lo<=eta<=hi with lo=1/emax, hi=1 by second-order Taylor bounds on cells of the primitive cell
        a=np.array([[0,1,1],[1,0,1],[1,1,0]])*np.pi; M2=(abs(s.v)*(s.G**2).sum(1)).sum(); n=24; tot=0; best=[9,-9]
        t=(np.array(np.meshgrid(*[np.arange(n)]*3,indexing='ij')).reshape(3,-1).T+.5)/n
        while len(t):
            rho=np.pi*3**.5/n*(1+1e-9); bad=[]
            for q in np.array_split(t,len(t)//20000+1):
                x=q@a; P=x@s.G.T; f=np.cos(P)@s.v; gr=np.sqrt(((np.sin(P)*s.v)@s.G)**2@np.ones(3)); e=gr*rho+.5*M2*rho**2+1e-9
                best=[min(best[0],f.min()),max(best[1],f.max())]; bad.append(q[(f-e<s.emin)|(f+e>1)])
            tot+=len(t); b=np.concatenate(bad)
            if best[0]<s.emin or best[1]>1 or n>6000: return False,best,tot
            n*=2; t=(b[:,None,:]+np.array(list(itertools.product((-.5,.5),repeat=3)))[None]/n).reshape(-1,3)
        return True,best,tot
    def major(s,mu):
        # eps0 = trig polynomial, delta with eps0+delta >= 1/(eta-mu) everywhere (l1 bound of the residual 1-eps0*(eta-mu))
        n=s.n; a=np.array([[0,1,1],[1,0,1],[1,1,0]]); f=np.array(np.meshgrid(*[np.arange(n)/n]*3,indexing='ij')).reshape(3,-1).T@(a*np.pi)
        v=np.concatenate([np.cos(q@s.G.T)@s.v for q in np.array_split(f,20)]).reshape(n,n,n); F=np.fft.fftn(1/(v-mu)).real/n**3
        N=n//2-1; idx=np.arange(-N,N+1); E=F[np.ix_(idx%n,idx%n,idx%n)]; E=(E+E[::-1,::-1,::-1])/2
        s.N=N; s.E=E; s.a=a
        w=max(abs((s.G@a.T)//2).max(),0); L=2*(N+w)+1; r=np.zeros((L,)*3); r[(N+w,)*3]=1.
        for g,c in zip(s.G,s.v):
            j=(a@g)//2; c=c-mu if not g.any() else c
            sl=tuple(slice(w+j[i],w+j[i]+2*N+1) for i in range(3)); r[sl]-=c*E
        rho=abs(r).sum()+ (2*N+1)**3*len(s.G)*4*U*abs(E).max(); s.rho=rho; s.delta=rho/(s.emin-mu)*(1+1e-9)+1e-12
        return rho,s.delta
    def eps(s,g):
        d=((g[:,None]-g[None])@s.a.T)//2; return s.E[tuple(np.moveaxis(d+s.N,-1,0))]
    def etam(s,g):
        if not hasattr(s,'T'):
            s.T=np.zeros((2*s.m+1,)*3); s.T[tuple((s.G+s.m).T)]=s.v
        d=g[:,None]-g[None]; ok=(abs(d)<=s.m).all(2); d=np.where(ok[...,None],d,0)+s.m; return np.where(ok,s.T[tuple(np.moveaxis(d,-1,0))],0.)
    def prep(s,w2):
        s.lcap=(w2*1.35)**2; s.mu=s.lcap/s.R**2; assert s.mu<s.emin/2; r=s.major(s.mu)
        n=int(s.R)+3; x=np.arange(-n,n+1); g=np.array(np.meshgrid(x,x,x,indexing='ij')).reshape(3,-1).T; s.big=g[((g[:,0]-g[:,1])%2==0)&((g[:,1]-g[:,2])%2==0)]; return r
    def at(s,k):
        """rigorous a,b : A_k has exactly two eigenvalues <= b^2 and both are <= a^2 (k dyadic, not a lattice vector)"""
        q=s.big+k; n2=(q*q).sum(1); I=n2<=s.R**2; g=s.big[I]; q=q[I]; n2=n2[I]; N=len(g); et=s.etam(g)
        # upper bound: trial fields H=q x Y
        nn,b=frame(g,k); w,z=eigh(amat(et,b,b),subset_by_index=[0,1],check_finite=False); B0=b/nn[:,None,None]
        curlH=np.einsum('gix,gij->jgx',b,z.reshape(N,2,2)); Y=curlH/n2[None,:,None]
        H=-np.cross(q[None],Y); u=np.cross(q[None],H); Nm=np.einsum('igx,jgx->ij',H,H); Am=np.einsum('igx,gh,jhx->ij',u,et,u)
        Am=(Am+Am.T)/2; a2=eigh(Am,Nm,eigvals_only=True)[1]+2e-8; M=(a2-1e-8)*Nm-Am; assert abs(Nm-np.eye(2)).max()<1e-6 and err2(u,et)<1e-9
        assert M[0,0]>1e-9 and M[1,1]>1e-9 and M[0,0]*M[1,1]-M[0,1]**2>1e-17
        # lower bound
        E=s.eps(g); E[np.arange(N),np.arange(N)]+=s.delta; F=inv(E,check_finite=False); F=(F+F.T)/2; X=2*F-F@E@F; X=(X+X.T)/2
        err=8*N*U*np.linalg.norm(F)**2*np.linalg.norm(E); assert err<1e-8; X[np.arange(N),np.arange(N)]+=s.mu-1e-7
        s.last=dict(q=q,X=X,Y=Y,H=H,et=et,N=N)
        K=(q@q.T)[:,:,None,None]*np.eye(3)-q[None,:,:,None]*q[:,None,None,:]   # (q.q')d_ij - q'_i q_j
        A=(X[:,:,None,None]*K).transpose(0,2,1,3).copy(); pw=np.maximum(.7,1/n2); i=np.arange(N); A[i,:,i,:]+=(pw[:,None]*q)[:,:,None]*q[:,None,:]
        A=A.reshape(3*N,3*N); A=(A+A.T)/2
        w,z=eigh(amat(X,b,b),subset_by_index=[0,2],check_finite=False); b2=min(w[2]-2e-5,s.lcap); V=(z.reshape(N,2,3)[:,1,None,:2]*B0[:,0,:,None]-z.reshape(N,2,3)[:,0,None,:2]*B0[:,1,:,None]).reshape(3*N,2)
        s.last['V']=V
        c=1e-5; tr=np.trace(A); assert (3*N+10)*4*U*(tr+10)<1e-7
        A+=(2*V)@V.T; A[np.arange(3*N),np.arange(3*N)]-=b2+c
        try: cholesky(A,lower=True,check_finite=False,overwrite_a=True)
        except LinAlgError: return a2**.5*(1+1e-12),0.
        return a2**.5*(1+1e-12),b2**.5*(1-1e-12)
VERT=[np.array(v,float) for v in itertools.product((-1,1),repeat=3)]
def vertex(s,h,w1,w2):
    """second-order test on the cube centre+[-h,h]^3 (uses the data of the last call of at): B_k has >=2 eigenvalues <=w1^2 (matrix convexity
    in k: only the 8 vertices matter) and <=2 eigenvalues <=w2^2 (affine minorant in k: only the 8 vertices matter)"""
    L=s.last; q,X,H,et,N,V=L['q'],L['X'],L['H'],L['et'],L['N'],L['V']; l1,l2=w1*w1,w2*w2; I=np.arange(N); e=np.eye(3)
    if l2/(s.R-3**.5*h*(1+1e-9))**2>s.mu: return False
    pw=np.maximum(.7,1/(q*q).sum(1)); Nm=np.einsum('igx,jgx->ij',H,H)
    for v in VERT:
        p=q+h*v; u=np.cross(p[None],H); d=np.einsum('gx,igx->ig',p,H); F=np.einsum('igx,gh,jhx->ij',u,et,u)+(d*pw)@d.T; assert err2(u,et,d,pw)<1e-9
        M=(l1-1e-8)*Nm-(F+F.T)/2
        if not(M[0,0]>1e-9 and M[1,1]>1e-9 and M[0,0]*M[1,1]-M[0,1]**2>1e-15): return False
    cholesky(X-1e-3*np.eye(N),lower=True,check_finite=False)          # X>=0 (needed to drop the square of the shift)
    P=(X[:,:,None,None]*((q@q.T)[:,:,None,None]*e-q[None,:,:,None]*q[:,None,None,:])).transpose(0,2,1,3).copy()
    P[I,:,I,:]+=(pw[:,None]*q)[:,:,None]*q[:,None,:]; P=P.reshape(3*N,3*N); sh=2*V@V.T; c=1e-5; assert (3*N+10)*4*U*(np.trace(P)+10)*2<1e-6
    Q=[]
    for i in range(3):
        J=((q[:,i][:,None]+q[:,i][None])[:,:,None,None]*e-q[None,:,:,None]*e[i][None,None,None,:]-e[i][None,None,:,None]*q[:,None,None,:])
        J=(X[:,:,None,None]*J).transpose(0,2,1,3).copy(); J[I,:,I,:]+=pw[:,None,None]*(q[:,:,None]*e[i][None,None]+e[i][None,:,None]*q[:,None,:]); Q.append(J.reshape(3*N,3*N))
    P=(P+P.T)/2+sh; P[np.arange(3*N),np.arange(3*N)]-=l2+c; Q=[(J+J.T)/2 for J in Q]
    for v in VERT:
        try: cholesky(P+h*(v[0]*Q[0]+v[1]*Q[1]+v[2]*Q[2]),lower=True,check_finite=False,overwrite_a=True)
        except LinAlgError: return False
    return True
D=1<<14
def outside(c,h):  # cube centre c, half side h (integers, unit 1/D) disjoint from x>=y>=z>=0, x<=1, x+y+z<=3/2
    x,y,z=c; return x+h<y-h or y+h<z-h or z+h<0 or x-h>D or 2*(x+y+z-3*h)>3*D
def cover(cr,w1,w2,maxsec=1e9,out=None):
    r=cr.prep(w2); print('mu %.5f rho %.2e delta %.2e'%(cr.mu,r[0],r[1]),flush=True); h=D//8
    st=[(x*h,y*h,z*h,h) for x in (1,3,5,7) for y in (1,3,5,7) for z in (1,3,5,7)]; t0=time.time(); ne=nt=0; mr=9; cnt={}
    f=open(out,'w') if out else None
    while st:
        x,y,z,h=st.pop()
        if outside((x,y,z),h): continue
        a,b=cr.at(np.array((x,y,z))/D); ne+=1; r=min(w1-a,b-w2); need=3**.5*h/D*(1+1e-12)
        t2=False
        if r<need and r>0 and h<=D//8 and (x-h or y-h or z-h): t2=vertex(cr,h/D,w1,w2)
        if r>=need or t2:
            nt+=1; key=(D//h,1+t2); cnt[key]=cnt.get(key,0)+1
            if f: f.write('%d %d %d %d %d %.9f %.9f\n'%(x,y,z,h,1+t2,a,b))
        elif r<=0 or h==1: print('FAIL at k',np.array((x,y,z))/D,'a %.6f b %.6f'%(a,b)); return False
        else:
            hh=h//2; st+=[(x+i*hh,y+j*hh,z+l*hh,hh) for i in (1,-1) for j in (1,-1) for l in (1,-1)]
        if time.time()-t0>maxsec: print('TIME evals',ne,'tiles',nt,cnt,'stack',len(st)); return None
    print('COVERED evals',ne,'tiles',nt,cnt,'sec %.0f'%(time.time()-t0)); return True
def listcheck(cr,w1,w2,L):
    """property (F) or (V) for each cube of the list L, without division; prints centre, half side, 1 for (F) or 2 for (V), alpha, beta"""
    r=cr.prep(w2); print('mu %.5f rho %.2e delta %.2e'%(cr.mu,r[0],r[1]),flush=True); cnt=[0,0,10**9,0]
    for x,y,z,h in L:
        a,b=cr.at(np.array((x,y,z))/D); r=min(w1-a,b-w2); p=1 if r>=3**.5*h/D*(1+1e-12) else 2; cnt[2:]=min(cnt[2],cr.last['N']),max(cnt[3],cr.last['N'])
        if r<=0: print('FAIL at the centre',x,y,z,h,'%.9f %.9f'%(a,b)); return False,cnt
        if p==2 and not vertex(cr,h/D,w1,w2): print('FAIL at a vertex',x,y,z,h,'%.9f %.9f'%(a,b)); return False,cnt
        print(x,y,z,h,p,'%.9f %.9f'%(a,b),flush=True); cnt[p-1]+=1
    return len(L)>0,cnt
if __name__=="__main__":
    nm=sys.argv[1]; cr=Cr(nm)
    for m in sys.argv[2].split(','):
        if m=='sym': print(nm,'symmetry',cr.sym(),'coefficients',len(cr.c))
        if m=='table':
            f=__file__.rsplit('/',1)[0]+'/../coefficients/%s.txt'%nm; t={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(f) if l[0]!='#'}; print(nm,'coefficient file agrees:',t=={tuple(map(int,g)):int(v) for g,v in cr.c.items()})
        if m=='range': t=time.time(); rr=cr.rng(); print(nm,'range 1<=eps<=%.3f'%cr.cl['emax'],rr[0],'samples of eta %.6f to %.6f'%tuple(rr[1]),'cells',rr[2],'%.0f s'%(time.time()-t),flush=True)
        if m=='list':
            w1,w2=float(sys.argv[3]),float(sys.argv[4])
            if sys.argv[5]=='cube': L=[tuple(map(int,sys.argv[6:10]))]
            else: i,n=int(sys.argv[6]),int(sys.argv[7]); L=[tuple(map(int,l.split()[:4])) for l in open(sys.argv[5])][i:i+n]
            ok,cnt=listcheck(cr,w1,w2,L); print('PIECE',nm,w1,w2,*sys.argv[6:],'cubes',len(L),'(F)',cnt[0],'(V)',cnt[1],'N',cnt[2],'to',cnt[3],'cpu %.0f s'%time.process_time(),'PROVED' if ok else 'NOT PROVED',flush=True)
        if m=='cover':
            w1=float(sys.argv[3]) if len(sys.argv)>3 else cr.cl['w1']; w2=float(sys.argv[4]) if len(sys.argv)>4 else cr.cl['w2']; ms=float(sys.argv[5]) if len(sys.argv)>5 else 1e9
            print('START',nm,w1,w2,'width %.4f'%(2*(w2-w1)/(w1+w2)),time.strftime('%d %b %H:%M:%S'),flush=True); r=cover(cr,w1,w2,ms,sys.argv[6] if len(sys.argv)>6 else None); print('RESULT',nm,w1,w2,'PROVED' if r else 'NOT PROVED',time.strftime('%d %b %H:%M:%S'),flush=True)
