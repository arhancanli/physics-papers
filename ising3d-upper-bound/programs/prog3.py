# Program 3, second half: exact rational evaluation of the polynomials of prog3.cpp; own bounds for the integrals J(x) (midpoint rule with a bound
# of the second derivative, two-sided tail) and own proof of f > 0 (Bernstein coefficients). These two parts use double precision with the allowances
# written below. usage: prog3.py cert.txt poly.bin P/Q ... ; exit code 0 only if the last value is verified
import numpy as np,sys,itertools,time
from fractions import Fraction as Fr
from math import comb,erf,sqrt,pi,exp
def load(fn):
    b=open(fn,'rb').read();no,NE,OF=map(int,np.frombuffer(b,np.int32,3));p=12;Zc=np.frombuffer(b,np.int64,no*NE,p).reshape(no,NE);p+=8*no*NE;osz=np.frombuffer(b,np.int32,no,p);p+=4*no
    a=np.frombuffer(b,np.uint64,2*8*no*NE,p).reshape(no,NE,8,2);return no,NE,OF,Zc,osz,a
def big(lohi):lo=int(lohi[0]);hi=int(lohi[1]);hi-=(hi>>63)<<64;return hi*(1<<64)+lo
# Green function: J(x)=int_0^inf prod p_{x_i}(s) ds, p_n(s)=e^{-2s}I_n(2s)=(1/2pi)int e^{-2s(1-cos t)}cos nt dt. Midpoint rule; |p_n^(j)|<=a_j(s)=(1/2pi)int (2-2cos t)^j e^{..} decreasing in s
def green(X,N=3000,Sm=1e5,M=8192):
    ed=[0.]
    while ed[-1]<Sm:ed.append(min(Sm,ed[-1]+(1+ed[-1])/N))
    ed=np.array(ed);mid=(ed[1:]+ed[:-1])/2;d=np.diff(ed);th=2*np.pi*np.arange(M//2+1)/M;w=np.full(M//2+1,2./M);w[0]=w[-1]=1./M;q=2-2*np.cos(th);C=np.array([np.cos(n*th) for n in range(5)])*w
    p=np.empty((5,len(mid)));a=np.empty((3,len(mid)))
    for i in range(0,len(mid),256):
        E=np.exp(-np.outer(q,mid[i:i+256]));p[:,i:i+256]=C@E;E=np.exp(-np.outer(q,ed[:-1][i:i+256]));a[:,i:i+256]=np.array([w,w*q,w*q*q])@E
    # aliasing of the M-point rule: 2 sum_k P(Skellam=kM-n) <= 4 exp(-(M-4)^2/(4 Sm)(1-small)) < 1e-60 ; rounding < 1e-13 per value
    h2=3*a[2]*a[0]**2+6*a[1]**2*a[0];err=(d**3/24*h2).sum()*(1+1e-6)+1e-12*d[ed[:-1]<50].sum()+3e-13*(d*a[0]**2).sum()
    out=[];r=1/sqrt(4*pi);tail=2*r**3/sqrt(Sm)
    for x in X:
        v=(p[abs(x[0])]*p[abs(x[1])]*p[abs(x[2])]*d).sum();lo=np.prod([1-n*n*pi**2*(1+1/Sm)/(16*Sm)-1e-9 for n in x]);hi=(1+1/(8*Sm)+1e-9)**3
        out.append((v-err+tail*lo,v+err+tail*hi))
    return out
def fpos(X,c,tol=1e-9):# f(k)=sum c_X avg prod cos(n_i k_i) as a polynomial in u=cos k on [-1,1]^3, Bernstein coefficients, bisection
    T=np.zeros((5,5));T[0,0]=1;T[1,1]=1
    for n in range(2,5):T[n,1:]=2*T[n-1,:-1];T[n]-=T[n-2]
    A=np.zeros((5,5,5))
    for x,ci in zip(X,c):
        for q in itertools.permutations(x):A+=ci/6*np.einsum('i,j,k',T[q[0]],T[q[1]],T[q[2]])
    S=np.array([[sum(comb(j,l)*2.**l*(-1)**(j-l) for l in [i]) if i<=j else 0 for j in range(5)] for i in range(5)]) # u^j=(2w-1)^j
    B=np.array([[comb(i,j)/comb(4,j) if j<=i else 0 for j in range(5)] for i in range(5)])@S
    b=np.einsum('ai,bj,ck,ijk->abc',B,B,B,A)[None];nb=0;mn=9
    H=np.zeros((2,5,5))
    for i in range(5):
        for j in range(i+1):H[0,i,j]=comb(i,j)/2**i
        for j in range(i,5):H[1,i,j]=comb(4-i,j-i)/2**(4-i)
    for lev in range(40):
        nb+=len(b);co=b[:,::4,::4,::4].reshape(len(b),-1).min();mn=min(mn,co)
        if co<0:return False,nb,co
        b=b[b.reshape(len(b),-1).min(1)<=tol]
        if not len(b):return True,nb,mn
        ax=1+lev%3;b=np.concatenate([np.moveaxis(np.tensordot(H[h],b,(1,ax)),0,ax) for h in(0,1)])
        if len(b)>4e5:return None,nb,mn
    return None,nb,mn
if __name__=='__main__':
    t0=time.time();ln=open(sys.argv[1]).read().split('\n');X=[list(map(int,l.split()[:3])) for l in ln[2:13]];c=[int(l.split()[3]) for l in ln[2:13]];SC=1<<34;assert X[0]==[0,0,0] and len({tuple(sorted(map(abs,x))) for x in X})==11
    G=green(X);print('J0 in [%.10f, %.10f]  6(J0-J1)=1: %s'%(*G[0],6*(G[0][0]-G[1][1])<=1<=6*(G[0][1]-G[1][0])))
    Uup=sum(ci*(g[1] if ci>0 else g[0]) for ci,g in zip(c,G))/SC;U=int(Uup*SC)+64;print('U own %.9f  (%.0fs)'%(U/SC,time.time()-t0))
    ok,nb,mn=fpos(X,[a/SC for a in c]);print('f>=0 (Bernstein): %s boxes %d smallest corner value %.3e f(0) %.6f'%(ok,nb,mn,sum(c)/SC))
    no,NE,OF,Zc,osz,a=load(sys.argv[2]);assert int(osz.sum())==1<<18 and int(Zc.sum())==1<<25
    nz=[(o,e,k) for o,e,k in zip(*np.nonzero((a!=0).any(3)))];P_={}
    for o,e,k in nz:P_.setdefault(o,[]).append((e,k,big(a[o,e,k])))
    for pq in sys.argv[3:]:
        r=Fr(pq);p,q=r.numerator,r.denominator;pw=[p**e*q**(NE-1-e) for e in range(NE)];c0=2*(r*r+1)/(r*r-1);best=None;pos=0
        for o in range(no):
            num=sum(pw[e]*(v if k<7 else -2*U*v) for e,k,v in P_[o]);den=sum(int(z)*w for z,w in zip(Zc[o],pw) if z)
            R=Fr(num,den);pos+=R-c[0]+c0*U>=0
            if best is None or R>best:best=R;bo=o
        m=(best-c[0]+c0*U)/SC;print('RESULT program3 r=%s K=%.10f c0=%.6f max R %.9f orbits>=0: %d  : %s (%.0fs)'%(pq,.5*np.log(float(r)),float(c0),float(m),pos,'VERIFIED' if m<0 and ok else 'REFUSED',time.time()-t0),flush=True)
    sys.exit(0 if m<0 and ok else 1)
