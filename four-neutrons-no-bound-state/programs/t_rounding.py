# Rounding lemma of the paper: numbers and tests (double precision and 40 digits; the norms N1, N2 are plain quadratures, not bounds).
# (1) error e(x) of the sine at the angular nodes, in units u=2^-53   (2) Gauss rules against 40 digits   (3) norms of the kernel of absolute values at 42 values of q   (4) block entries against an own evaluation with 40 digits
import sys,os,json,resource; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from p2_point import *
import p2_point, p1_interval, mpmath as mp
from p1_base import rcells
mp.mp.dps=40; u=2.**-53
ge=p1_interval.gcells(); xg,wg=np.polynomial.legendre.leggauss(18); GA=np.concatenate([a+(b-a)*(xg+1)/2 for a,b in zip(ge[:-1],ge[1:])]); WA=np.concatenate([wg*(b-a)/2 for a,b in zip(ge[:-1],ge[1:])])*np.sin(GA); XA=np.cos(GA)
EA=np.array([float(abs(mp.mpf(float(s))-mp.sin(mp.mpf(float(g))))) for s,g in zip(np.sqrt(np.maximum(0,1-XA*XA)),GA)])/u # program 1 takes sqrt(1-x*x)
xs2,ws2=cells(XC,14); e2=max(float(abs(mp.mpf(float(a))-mp.sqrt(1-mp.mpf(float(b))**2))) for a,b in zip(np.sqrt((1-xs2)*(1+xs2)),xs2))/u
print('(1) sine at the nodes: program 1 largest error %.0f u, above 50 u at %d of %d nodes; program 2 %.1f u'%(EA.max(),(EA>50).sum(),len(EA),e2))
# (2) Gauss nodes: numpy against mpmath; radial rule of program 1 (weight r^2, Lanczos + eigenvalue routine) through exactness on polynomials
def gl(n): # Newton on the three-term recurrence, 40+ digits
    X=[];W=[]
    for k in range(n):
        z=mp.cos(mp.pi*(k+mp.mpf(3)/4)/(n+mp.mpf(1)/2))
        for _ in range(12):
            p0,p1=mp.mpf(1),z
            for m in range(2,n+1): p0,p1=p1,((2*m-1)*z*p1-(m-1)*p0)/m
            d=n*(z*p1-p0)/(z*z-1); z=z-p1/d
        X.append(z); W.append(2/((1-z*z)*d*d))
    return X[::-1],W[::-1]
WG_=[]
ne=[]
for n in range(4,25):
    X,W=gl(n); a,b=np.polynomial.legendre.leggauss(n); ne.append(max(float(abs(mp.mpf(float(p))-q)) for p,q in zip(a,X))/u); WG_.append(max(float(abs(mp.mpf(float(p))/q-1)) for p,q in zip(b,W))/u)
print('(2) Gauss rules with 4 to 24 nodes: largest node error %.1f u, largest relative weight error %.0f u at %d nodes'%(max(ne),max(WG_),4+int(np.argmax(WG_))))
def rad_exact(a,b,n): # Gauss nodes for r^2 dr by Newton on the orthogonal polynomial (moments, high precision)
    mp.mp.dps=60; a,b=mp.mpf(a),mp.mpf(b); X,W=gl(n+2); X=[a+(b-a)*(z+1)/2 for z in X]; W=[w*(b-a)/2*z*z for z,w in zip(X,W)]; q=[mp.mpf(1)/mp.sqrt(sum(W))]*len(X); qp=[mp.mpf(0)]*len(X); al=[];be=[];b0=mp.mpf(0)
    for k in range(n):
        z=[(t*v-b0*o) for t,v,o in zip(X,q,qp)]; aa=sum(w*v*zz for w,v,zz in zip(W,q,z)); z=[zz-aa*v for zz,v in zip(z,q)]; b0=mp.sqrt(sum(w*zz*zz for w,zz in zip(W,z))); al.append(aa); be.append(b0); qp,q=q,[zz/b0 for zz in z] if k<n-1 else q
    M=mp.matrix(n,n)
    for k in range(n):
        M[k,k]=al[k]
        if k<n-1: M[k,k+1]=M[k+1,k]=be[k]
    E,Q=mp.eigsy(M); o=sorted((E[k],sum(W)*Q[0,k]**2) for k in range(n)); mp.mp.dps=40; return o
WR_=[]
for a,b in ((0.,.3),(.8,1.6),(20.,21.2),(0.,.001)):
    R,W,_=rcells([a,b],12); o=np.argsort(R); ex=rad_exact(a,b,12); print('   radial rule on [%g,%g]: node error/b %.0f u, relative weight error %.0f u'%(a,b,max(float(abs(mp.mpf(float(R[k]))-e[0])) for k,e in zip(o,ex))/b/u,max(float(abs(mp.mpf(float(W[k]))/e[1]-1)) for k,e in zip(o,ex))/u)); WR_.append(max(float(abs(mp.mpf(float(W[k]))/e[1]-1)) for k,e in zip(o,ex))/u)
# (3) N1=|g^abs g^abs/T|, N2=|e(x) (a+b) g' g'/T| in the weighted norm (sum over channels, int int 8 pi^2 int dx), g^abs=k^l sum|c|e^{-al k^2}, g'=(1+k)^l sum|c|e^{-al k^2/2}; e(x)=50 plus the error of (1)
def gabs(k2,half): k=np.sqrt(k2); e=np.exp(-k2[...,None]*AL/(2 if half else 1)); return np.stack([sqrt(MULT[t])*sum(((1+k) if half else k)**l*(e@np.abs(c)) for l,c in zip(TT[t][3],TT[t][4])) for t in range(NT)],-1)
def norms(q,n,X,wx,ex,R=26.):
    E=2*q*q/3; br=breaks(q,R); Wm,_=cellweights(q,br,8); r,w,cell=nodes(br,[n]*(len(br)-1)); V=Wm[cell]*(r*r*w)[:,None]; o=np.zeros(2)
    for i,a in enumerate(r):
        b=r[:,None]; T=a*a+b*b+a*b*X+E; k12=np.maximum(b*b+a*a/4+a*b*X,0); k13=np.maximum(a*a+b*b/4+a*b*X,0); F=[(gabs(k12,z)**2@V[i])*np.einsum('bxt,bt->bx',gabs(k13,z)**2,V)/T**2 for z in (0,1)]; o+=np.array([(8*pi*pi*(F[0]@wx)).sum(),(8*pi*pi*((F[1]*((a+b)*ex)**2)@wx)).sum()])
    return np.sqrt(o)
QQ=[0.]+list(np.geomspace(1e-4,32,41)); N=np.array([norms(q,4,XA,WA,50+EA)+0 for q in QQ]); Nc=norms(2.,9,XA,WA,50+EA); print('(3) 42 values of q from 0 to 32: largest N1 %.3e at q=%.3g, largest N2 %.3e at q=%.3g (with e(x)=50: %.3e); 9 instead of 4 nodes per cell at q=2: relative change %.0e'%(N[:,0].max(),QQ[N[:,0].argmax()],N[:,1].max(),QQ[N[:,1].argmax()],max(norms(q,4,xs2,ws2,50.)[1] for q in QQ[30:41:2]),abs(Nc/norms(2.,4,XA,WA,50+EA)-1).max()))
D1=2*12.7*u*(5000*N[:,0].max()+11*N[:,1].max()); D2=2*6*u*(5000*N[:,0].max()+11*50*max(norms(q,4,xs2,ws2,1.)[1] for q in QQ)) # with a spare factor 2
M=mp.mpf
def cgm(j1,m1,j2,m2,J,Mz): # doubled integers, exact square root of a rational number (Racah formula)
    if m1+m2!=Mz or abs(m1)>j1 or abs(m2)>j2 or abs(Mz)>J or J>j1+j2 or J<abs(j1-j2): return M(0)
    f=lambda n:mp.factorial(n//2); s=M(0)
    for k in range(0,(j1+j2-J)//2+1):
        d=[2*k,j1+j2-J-2*k,j1-m1-2*k,j2+m2-2*k,J-j2+m1+2*k,J-j1-m2+2*k]
        if min(d)>=0: s+=M((-1)**k)/mp.fprod(f(z) for z in d)
    return s*mp.sqrt((J+1)*f(J+j1-j2)*f(J-j1+j2)*f(j1+j2-J)/f(j1+j2+J+2)*f(J+Mz)*f(J-Mz)*f(j1-m1)*f(j1+m1)*f(j2-m2)*f(j2+m2))
def Y(l,m,c,sg): # Y_lm at polar angle with cosine c, azimuth 0 (sg=1) or pi (sg=-1): explicit sum
    a=abs(m); s=mp.sqrt(1-c*c); P=sum(M((-1)**k)*mp.binomial(l,k)*mp.binomial(2*l-2*k,l)*mp.ff(l-2*k,a)*c**(l-2*k-a) for k in range((l-a)//2+1))/M(2)**l
    v=(-1)**a*mp.sqrt(M(2*l+1)/(4*mp.pi)*mp.factorial(l-a)/mp.factorial(l+a))*s**a*P*(sg**a); return v if m>=0 else (-1)**a*v
d=json.load(open(HERE+'/data/strength.json')); Ld=[(l_,[M(float(z)) for z in c]) for t in range(NT) for l_,c in zip(TT[t][3],TT[t][4])]
def g(t,Mj,kx,kz): # 2x2 spin matrix; coefficients: the doubles of the program
    S_,J=TT[t][1],TT[t][2]; k2=kx*kx+kz*kz; k=mp.sqrt(k2); c=kz/k; sg=1 if kx>=0 else -1; o=[[M(0)]*2 for _ in range(2)]; h=1/mp.sqrt(2)
    for l,co in zip(TT[t][3],TT[t][4]):
        rad=k**l*sum(M(float(z))*mp.exp(-M(float(a))*k2) for z,a in zip(co,AL))*(-1 if l==3 else 1)
        for ms in range(-S_,S_+1):
            if abs(Mj-ms)>l: continue
            v=cgm(2*l,2*(Mj-ms),2*S_,2*ms,2*J,2*Mj)*rad*Y(l,Mj-ms,c,sg)
            if S_==0: o[0][1]+=v*h; o[1][0]-=v*h
            elif ms==1: o[0][0]+=v
            elif ms==-1: o[1][1]+=v
            else: o[0][1]+=v*h; o[1][0]+=v*h
    return o
def entry(a,b,E,xs,ws,j,A,B): # block entry <A|K_j|B>, A=(t,I,l)
    t,I,l=A; u_,I_,l_=B; a,b,E=M(float(a)),M(float(b)),M(float(E)); z=M(0); Jt,Ju=TT[t][2],TT[u_][2]
    for x,w in zip(xs,ws):
        x=M(float(x)); s=mp.sqrt((1-x)*(1+x)); T=a*a+b*b+a*b*x+E; G1={m:g(t,m,-b*s,-(b*x+a/2)) for m in range(-Jt,Jt+1)}; G2={m:g(u_,m,-b*s/2,-(a+b*x/2)) for m in range(-Ju,Ju+1)}; v=M(0)
        for m in range(-min(I,j),min(I,j)+1,2):
            L=cgm(I,m,2*l,0,j,m)*mp.sqrt(M(2*l+1)/(4*mp.pi))
            for n in range(-I_,I_+1,2):
                mu=(m-n)//2
                if abs(mu)>l_: continue
                R=cgm(I_,n,2*l_,m-n,j,m)*Y(l_,mu,x,1); K=M(0)
                # pair state g_t(k12;s1 s2) with third spin s3 on the left, g_u(k13;s1 s3) with third spin s2 on the right (exchange of particles 2 and 3)
                for s1 in (0,1):
                    for s2 in (0,1):
                        for s3 in (0,1):
                            m3=1-2*s3; m2=1-2*s2
                            if abs(m-m3)<=2*Jt and abs(n-m2)<=2*Ju: K+=cgm(2*Jt,m-m3,1,m3,I,m)*cgm(2*Ju,n-m2,1,m2,I_,n)*G1[(m-m3)//2][s1][s2]*G2[(n-m2)//2][s1][s3]
                v+=L*R*K
        z+=M(float(w))*v/T
    return z*8*mp.pi**2/(j+1)
rng=np.random.default_rng(3); worst=0; wr_=0
for q in (.01,1.,10.):
    E=2*q*q/3; r=np.array([.3*q+.01,.67*q+.02,1.7,4.1,9.3]); nx=8; BS,X,tot=blocks(r,None,E,13,nx); xs,ws=p2_point.cells(XC,nx); mx=max(np.abs(v).max() for v in X.values())
    for _ in range(14):
        k=list(BS)[rng.integers(len(BS))]; n1,n2=rng.integers(len(BS[k]),size=2); i,m_=rng.integers(len(r),size=2); ex=entry(r[i],r[m_],E,xs,ws,k[0],BS[k][n1],BS[k][n2]); dv=X[k][n1,i,n2,m_]; er=abs(float(ex-M(float(dv))))
        t,u_=BS[k][n1][0],BS[k][n2][0]; T0=(r[i]**2+r[m_]**2)/2+E; kk=np.linspace(0,1,401); cx=2*kk-1; k12=np.maximum(r[m_]**2+r[i]**2/4+r[i]*r[m_]*cx,0); k13=np.maximum(r[i]**2+r[m_]**2/4+r[i]*r[m_]*cx,0); f=lambda h:8*pi*pi*(gabs(k12,h)[:,t]*gabs(k13,h)[:,u_]/(r[i]**2+r[m_]**2+r[i]*r[m_]*cx+E)).max(); bd=12.7*u*(5000*f(0)+11*50*(r[i]+r[m_])*f(1)); worst=max(worst,er/bd); wr_=max(wr_,er)
        if _<3: print('q',q,k,BS[k][n1],BS[k][n2],'a,b',r[i],r[m_],'entry %.6e'%dv,'difference %.1e'%er,'bound of the lemma %.1e'%bd)
print('(4) 42 entries: largest difference %.1e, largest difference/bound %.1e'%(wr_,worst),'OK' if worst<1 else 'FAIL')
print('RESULT rounding: error of a block times sqrt(2j+1) <= %.1e (program 1), %.1e (program 2); needed 1.2e-6 for the Parseval rest, 1e-5 for the result'%(D1,D2),'OK' if max(D1,D2)<1.2e-6 and worst<1 and max(WG_)+max(WR_)+350<5000 and 3024+2*max(WG_)+350<5000 else 'FAIL','MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
