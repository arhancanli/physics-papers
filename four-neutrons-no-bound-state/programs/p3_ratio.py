# Program 3: plain values of the largest ratio in inequality (I) at single q, by a method that shares no code and no formula with programs 1 and 2 (it reads the same file data/strength.json).
# q along z, conserved J_z=m, product grid in (radius a, cos), azimuth by the trapezoidal rule; the smooth kernel is interpolated on the grid, the inverse weight M^-1 (narrow dip at a=-2q/3, where P=0)
# enters through a Gram matrix with a fine graded rule; largest eigenvalue by the Lanczos method.  No error bounds: this is a test, not a part of the proof.
# usage: p3_ratio.py q m,m,... Na,Nc,Nf [sgn=-1] [pw=2.4]      sgn=-1 changes the sign of the exchange term, pw multiplies the 3P2-3F2 part of U: controls that must give a ratio above 1
import json, math, os, resource, sys
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); _d=json.load(open(HERE+'/data/strength.json')); AL=np.array([float(x) for x in _d['alpha']])
RAW=[(ch['name'],t+1,l,np.array([float(x) for x in row])) for ch in _d['channels'] for t,cc in enumerate(ch['c']) for l,row in zip(ch['ls'],cc)]
CH=[('1S0',1),('1S0',2),('1D2',1),('3P0',1),('3P2',1),('3P2',2)]
QN={'1S0':(0,0),'1D2':(0,2),'3P0':(1,0),'3P2':(1,2)}        # S,J
def fact(n): return math.factorial(n)
def cg(j1,m1,j2,m2,J,M):                                      # Racah formula, integer or half integer arguments
    if m1+m2!=M or abs(m1)>j1 or abs(m2)>j2 or abs(M)>J or J<abs(j1-j2) or J>j1+j2: return 0.
    f=lambda x: fact(int(round(x)))
    pre=math.sqrt((2*J+1)*f(J+j1-j2)*f(J-j1+j2)*f(j1+j2-J)/f(j1+j2+J+1))
    pre*=math.sqrt(f(J+M)*f(J-M)*f(j1-m1)*f(j1+m1)*f(j2-m2)*f(j2+m2))
    s=0.
    for k in range(0,40):
        d=[k,j1+j2-J-k,j1-m1-k,j2+m2-k,J-j2+m1+k,J-j1-m2+k]
        if min(d)<-1e-9: continue
        s+=(-1)**k/np.prod([float(f(x)) for x in d])
    return pre*s
# states n=(t,M); each: list of (l, ml, matrix chi[s1,s2] (0=up,1=down), sign, coefficient vector)
def spinmat(S,ms):
    X=np.zeros((2,2))
    for i,a in enumerate((.5,-.5)):
        for j,b in enumerate((.5,-.5)): X[i,j]=cg(.5,a,.5,b,S,ms)
    return X
def states(fac=None):
    st=[]
    for t,(name,no) in enumerate(CH):
        S,J=QN[name]
        for M in range(-J,J+1):
            terms=[]
            for (nm,k,l,c) in RAW:
                if (nm,k)!=(name,no): continue
                ph={0:1.,1:1.,2:-1.,3:-1.}[l]                  # i^-l up to the common phase i^-1 of the odd waves
                for ms in range(-S,S+1):
                    ml=M-ms
                    if abs(ml)>l: continue
                    C=cg(l,ml,S,ms,J,M)
                    if C: terms.append((l,ml,ph*C*spinmat(S,ms),c/math.sqrt(.9)*(1. if fac is None else math.sqrt(fac[t]))))
            st.append((t,M,terms))
    return st
def solid(l,m,x,y,z):                                         # k^l Y_lm, polynomials written out, Condon-Shortley
    if m<0: return (-1)**m*np.conj(solid(l,-m,x,y,z))
    p=x+1j*y; r2=x*x+y*y+z*z; c=math.sqrt(1/(4*math.pi))
    if l==0: return c*np.ones_like(p)
    if l==1: return [c*math.sqrt(3)*z+0j, -c*math.sqrt(1.5)*p][m]
    if l==2: return [c*math.sqrt(5)/2*(3*z*z-r2)+0j, -c*math.sqrt(7.5)*z*p, c*math.sqrt(7.5)/2*p*p][m]
    if l==3: return [c*math.sqrt(7)/2*(5*z**3-3*z*r2)+0j, -c*math.sqrt(21)/4*(5*z*z-r2)*p, c*math.sqrt(105/2)/2*z*p*p, -c*math.sqrt(35)/4*p**3][m]
def gall(st,x,y,z):                                           # array (...,18,2,2): g_n(k;s1,s2)
    k2=x*x+y*y+z*z; ex=np.exp(-k2[...,None]*AL)
    out=np.zeros(x.shape+(len(st),2,2),complex); cs={}; cr={}
    for n,(t,M,terms) in enumerate(st):
        for l,ml,X,c in terms:
            if (l,ml) not in cs: cs[l,ml]=solid(l,ml,x,y,z)
            key=(t,l)
            if key not in cr: cr[key]=ex@c
            out[...,n,:,:]+=(cs[l,ml]*cr[key])[...,None,None]*X
    return out
_x,_w=np.polynomial.legendre.leggauss(40)
def kgrid():
    e=[0,.05,.1,.2,.4,.8,1.5,2.5,4,6,9,13,18,25,40]; X=[];W=[]
    for a,b in zip(e[:-1],e[1:]): X.append((a+b)/2+(b-a)/2*_x); W.append((b-a)/2*_w)
    return np.concatenate(X),np.concatenate(W)
def radial(fac=None):
    k,w=kgrid(); R=np.zeros((6,4,len(k)))
    for (nm,no,l,c) in RAW:
        t=CH.index((nm,no)); R[t,l]=k**l*(np.exp(-k[:,None]**2*AL)@c)/math.sqrt(.9)*(1. if fac is None else math.sqrt(fac[t]))
    same=np.array([[a[0]==b[0] for b in CH] for a in CH])
    return k,w,np.einsum('tlk,ulk->tuk',R,R)*same[:,:,None]
def D0H(ts,fac=None):
    k,w,RR=radial(fac)
    D=np.eye(6)-np.einsum('tuk,k->tu',RR,w)                    # k^2 dk /k^2
    H=np.array([np.einsum('tuk,k->tu',RR,w/(k*k+t)) for t in ts])
    return D,H
def lanczos(mul,N,it=60,seed=1):
    r=np.random.default_rng(seed); v=r.normal(size=N); v/=np.linalg.norm(v); V=[v]; al=[];be=[]
    for k in range(it):
        w=mul(V[-1]); al.append(w@V[-1])
        for u in V: w-=(u@w)*u
        for u in V: w-=(u@w)*u
        b=np.linalg.norm(w); be.append(b); V.append(w/b)
    e,U=np.linalg.eigh(np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1))
    vec=sum(c*u for c,u in zip(U[:,-1],V)); res=be[-1]*abs(U[-1,-1])
    return e,vec,res
def gl(e,n):
    x,w=np.polynomial.legendre.leggauss(n); return np.concatenate([(a+b)/2+(b-a)/2*x for a,b in zip(e[:-1],e[1:])]),np.concatenate([(b-a)/2*w for a,b in zip(e[:-1],e[1:])])
def lag(xn,y):
    w=np.array([1/np.prod(2*(xn[i]-np.delete(xn,i))) for i in range(len(xn))]); d=y[:,None]-xn[None]; d=np.where(d==0,1e-300,d); L=w/d; return L/L.sum(1)[:,None]
class P2:
    def __init__(s,q,m,Na,Nc,Nf,L=None,fac=None,sgn=1.,cw=.5):
        s.q,s.m=q,m; s.st=states(fac); L=L or 1.5*max(q,.8); x,_=np.polynomial.legendre.leggauss(Na); a=L*(1+x)/(1-x); c,_=np.polynomial.legendre.leggauss(Nc)
        s.a=np.repeat(a,Nc); s.c=np.tile(c,Na); s.n=Na*Nc; E=2*q*q/3; s.E=E; ss=2*q/3; s.sgn=sgn; s.Nf=Nf; s.t=np.array([t for t,_,_ in s.st]); s.MM=np.array([M for _,M,_ in s.st])
        base=max(ss,.02); e=np.unique(np.concatenate([[0],ss+base*np.array([-.97,-.8,-.5,-.25,-.1,0,.1,.25,.5,1,1.7]),np.geomspace(2.7*base+ss*0,40,14)])); e=e[e>=0]
        ra,wa=gl(e,8); ce=np.concatenate([-1+np.array([0,.0005,.002,.006,.015,.035,.08,.17,.35,.7,1.2,2.])]); rc,wc=gl(ce,8)
        D,H=D0H(.75*ra**2+E,fac); s.D=D; A,C=np.meshgrid(ra,rc,indexing='ij'); Pq=A*A+ss*ss+2*A*ss*C; p3=A*A+q*q/9-2*A*q/3*C; w=1+cw*(p3-q*q)/(p3+q*q) if q>0 else np.full_like(A,1+cw)
        M=(D+.5*Pq[...,None,None]*H[:,None])*w[...,None,None]/4; s.minM=np.linalg.eigvalsh(M).min()
        if s.minM<=0: raise ValueError('M not positive %g'%s.minM)
        Mi=np.linalg.inv(M)*(wa[:,None]*ra[:,None]**2*wc[None])[...,None,None]; La=lag(x,(ra-L)/(ra+L))*((2*L/(ra+L))[:,None]/(1-x)[None])**3; Lc=lag(c,rc)
        G=[np.einsum('ai,aj,ck,cl,actu->ikjltu',La,La,Lc*f,Lc*f,Mi,optimize=True) for f in (1.,(np.sqrt(1-rc**2)[:,None]/np.sqrt(1-c**2)[None]))]
        s.ch=[]; # Cholesky factors per (group of channels, M, s3)
        for g in ([0,1],[2],[3],[4,5]):
            Z=[np.linalg.cholesky((lambda B:(B+B.T)/2+1e-13*np.trace(B)/len(B)*np.eye(len(B)))(Gp.reshape(s.n,s.n,6,6)[:,:,g][:,:,:,g].transpose(2,0,3,1).reshape(len(g)*s.n,-1))) for Gp in G]
            J=QN[CH[g[0]][0]][1]
            for M_ in range(-J,J+1):
                for s3 in (0,1):
                    mu=int(round(m-M_-(.5-s3))); ns=[next(i for i in range(18) if s.t[i]==t and s.MM[i]==M_) for t in g]; s.ch.append((ns,s3,Z[mu%2]))
        s.im=0
    def dense(s):
        n=s.n; A=np.zeros((18,2,n,18,2,n),np.float32); f=2*np.pi*np.arange(s.Nf)/s.Nf; cf,sf=np.cos(f),np.sin(f); sn=np.sqrt(1-s.c**2); bx=(s.a*sn)[:,None]*cf; by=(s.a*sn)[:,None]*sf; bz=np.repeat((s.a*s.c)[:,None],s.Nf,1)
        ph=np.array([[np.exp(1j*(s.m-M-s2)*f) for M in s.MM] for s2 in (.5,-.5)])
        for i,j0 in [(i,j0) for i in range(n) for j0 in range(i,n,32)]:
            j=slice(j0,min(n,j0+32)); ax,az=s.a[i]*sn[i],s.a[i]*s.c[i]; X,Y,Zz=bx[j],by[j],bz[j]; T=s.a[i]**2+(s.a[j]**2)[:,None]+ax*X+az*Zz+s.E
            U=np.conj(gall(s.st,-(X+ax/2),-Y,-(Zz+az/2))).transpose(0,4,2,1,3); U=U.reshape(U.shape[0],2,18,-1); B=(gall(s.st,-(ax+X/2),-Y/2,-(az+Zz/2))/T[:,:,None,None,None]).transpose(0,4,1,3,2)
            for s2 in range(2):
                Bp=(B*ph[s2].T[None,None,:,None,:]).reshape(B.shape[0],2,-1,18)
                for s3 in range(2):
                    z=U[:,s2]@Bp[:,s3]*(2*np.pi/s.Nf)*(-s.sgn); s.im=max(s.im,abs(z.imag).max()); A[:,s3,i,:,s2,j]=z.real.transpose(1,2,0)
        return A
    def solve(s,it=45):
        A=s.dense(); n=s.n; N=36*n
        A=A.reshape(N,N)
        # only j>=i was filled: indices (n1,s,i | n2,s',j); use A + A^T - diagonal part
        idx=np.tile(np.arange(n),36); 
        def K(v): # v shape (18,2,n)
            v=v.astype(np.float32).ravel(); return (A@v+A.T@v-s.dg(v)).astype(float)
        s.D_=A.reshape(18,2,n,18,2,n)[:,:,np.arange(n),:,:,np.arange(n)] # (n,18,2,18,2)
        s.dg=lambda v:np.einsum('iabcd,cdi->abi',s.D_,v.reshape(18,2,n)).ravel()
        def L(v,tr):
            v=v.reshape(18,2,n); o=np.zeros_like(v)
            for ns,s3,Z in s.ch: u=np.concatenate([v[k,s3] for k in ns]); u=(Z.T if tr else Z)@u; [o.__setitem__((k,s3),u[r*n:(r+1)*n]) for r,k in enumerate(ns)]
            return o
        e,v,res=lanczos(lambda x:L(K(L(x,0)),1).ravel(),N,it); return e,v,res
if __name__=='__main__':
    q=float(sys.argv[1]); ms=[float(x) for x in sys.argv[2].split(',')]; Na,Nc,Nf=map(int,sys.argv[3].split(',')); o=dict(z.split('=') for z in sys.argv[4:]); sg=float(o.get('sgn',1)); pw=float(o.get('pw',1)); fac=[1.,1.,1.,1.,pw,pw]
    for m in ms:
        p=P2(q,m,Na,Nc,Nf,fac=fac,sgn=sg); e,v,res=p.solve(); v=v.reshape(18,2,-1)**2; ch=[v[p.t==t].sum() for t in range(6)]
        print('RESULT ratio q %g m %g grid %d,%d,%d sgn %g pw %g top %.4f residual %.0e | shares %s | lowest eigenvalue of D(0) %.5f | MB %.0f'%(q,m,Na,Nc,Nf,sg,pw,e[-1],res,' '.join('%.3f'%z for z in ch),np.linalg.eigvalsh(p.D)[0],resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)),flush=True)
