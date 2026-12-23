"""Exact diagonalisation tests (floating point, a guide) of every step of the torus theorem, on tori far smaller than the theorem needs.
LLL functions f(z) = F(z) exp(-|z|^2/4), magnetic length 1, rectangular torus a x b with a b = 2 pi N_phi, twist (t1,t2)."""
import numpy as np, itertools, math, sys, time
from math import comb, factorial as f
import scipy.sparse as sp
np.random.seed(7); fails=0; PART=sys.argv[1] if len(sys.argv)>1 else 'all'
def check(name,ok,extra=''):
    global fails; fails+=(not ok); print(('CHECK PASS ' if ok else 'CHECK FAIL ')+name,flush=True)
    if extra: print('    '+extra,flush=True)
class Torus:
    def __init__(s,Nphi,asp=1.0,tw=None):
        s.n=Nphi; s.a=math.sqrt(2*math.pi*Nphi*asp); s.b=2*math.pi*Nphi/s.a; s.L=min(s.a,s.b); s.t=np.random.rand(2) if tw is None else tw
    def psi(s,r):                                   # r complex array -> (len, Nphi)
        r=np.asarray(r).ravel(); x,y=r.real,r.imag; out=np.zeros((len(r),s.n),complex); c=math.sqrt(2*math.sqrt(math.pi)/s.a)
        for j in range(s.n):
            k0=2*math.pi/s.a*(j+s.t[0])
            for m in range(-9,10):
                k=k0+m*s.b; q=(y+k)**2/2; out[:,j]+=np.where(q<700,np.exp(1j*(x*y/2+k*x+2*math.pi*m*s.t[1])-q),0)
        return c*out
    def grid(s,n): g=(np.arange(n)+.5)/n; X,Y=np.meshgrid(g*s.a,g*s.b,indexing='ij'); return (X+1j*Y).ravel(), s.a*s.b/(2*math.pi*n*n)
    def modes(s,R,mmax,rho=2.6,nf=96):               # <Per t_R e_m | psi_j>, array (len R, mmax+1, Nphi)
        R=np.asarray(R).ravel(); th=2*np.pi*np.arange(nf)/nf; w=rho*np.exp(1j*th); z=(R[:,None]+w[None,:])
        g=s.psi(z).reshape(len(R),nf,s.n)*np.exp(-0.5j*np.imag(w[None,:]*np.conj(R[:,None])))[:,:,None]
        F=np.fft.fft(g,axis=1)/nf; m=np.arange(mmax+1)
        lg=np.array([math.lgamma(q+1)/2 for q in m]); return F[:,:mmax+1,:]*np.exp(rho**2/4+lg-m*math.log(rho/math.sqrt(2)))[None,:,None]
    def lat(s,c,R=8): 
        m=np.arange(-R,R+1); X,Y=np.meshgrid(m*s.a,m*s.b); return float(np.exp(-c*(X**2+Y**2)).sum()-1)
class Fock:
    def __init__(s,modes,Nmax):
        s.m=modes; s.B=[list(itertools.combinations_with_replacement(range(modes),N)) for N in range(Nmax+1)]
        s.ix=[{o:i for i,o in enumerate(b)} for b in s.B]; s.ad={}
        for N in range(1,Nmax+1):
            for j in range(modes):
                r=[];d=[]
                for o in s.B[N-1]: r.append(s.ix[N][tuple(sorted(o+(j,)))]); d.append(math.sqrt(o.count(j)+1))
                s.ad[N,j]=sp.csr_matrix((d,(r,range(len(r)))),shape=(len(s.B[N]),len(s.B[N-1])))      # a_j^dag : N-1 -> N
    def create(s,co,V,N):                             # co (batch,modes): creation operator sum_j co_j a_j^dag applied to rows of V (batch, dim N-1)
        out=np.zeros((V.shape[0],len(s.B[N])),complex)
        for j in range(s.m): out+=co[:,j,None]*(s.ad[N,j]@V.T).T
        return out
def vecs(F,cr,terms,n):                                # cr[m] = (batch,modes) creation coefficients of mode m; terms {tuple of modes: coefficient}
    memo={(): np.ones((cr[0].shape[0],1),complex)}
    def st(t):
        if t not in memo: memo[t]=F.create(cr[t[-1]],st(t[:-1]),len(t))
        return memo[t]
    return sum(c*st(tuple(sorted(t))) for t,c in terms.items())
def Tp(p): return {(i,j,p-i-j): math.sqrt(f(p)/(f(i)*f(j)*f(p-i-j)*3**p)/6) for i in range(p+1) for j in range(p+1-i)}
def tens(*L):
    out={():1.0}
    for D in L:
        o={}
        for a,x in out.items():
            for b,y in D.items(): k=tuple(sorted(a+b)); o[k]=o.get(k,0)+x*y
        out=o
    return out
def add(o,d,c):
    for k,v in d.items(): o[k]=o.get(k,0)+c*v
vp=lambda x: 1.0 if x==0 else math.exp(x*math.log(x)-x-math.lgamma(x+1))
def fq2(q): 
    d={}
    for i in range(q+1): add(d,{tuple(sorted((i,q-i))):math.sqrt(f(q)/(f(i)*f(q-i)*2**q)/2)},1)
    return d
def xi(k,D):                                          # W_n xi_D as a creation polynomial
    n=3+k; out={}
    for p in range(D+1):
        c=(-1)**(D-p)*math.sqrt(comb(D,p)*(k/n)**p*(3/n)**(D-p)); add(out,tens(Tp(p),{(D-p,):1.0} if k==1 else fq2(D-p)),c)
    return out
def VT(T,F,n=30):
    R,w=T.grid(n); c=T.psi(R).conj(); v=F.create(c,F.create(c,F.create(c,np.ones((len(R),1),complex),1),2),3)/math.sqrt(6)
    return 3*w*(v.T@v.conj()),R,w,v
def lift3(F,V,N):                                      # L_3(V) on N particles
    lam,U=np.linalg.eigh(V); H=np.zeros((len(F.B[N]),)*2,complex)
    for x,u in zip(lam,U.T):
        if abs(x)<1e-13: continue
        Bd=sp.csr_matrix((len(F.B[N]),len(F.B[N-3])),dtype=complex)
        for i,o in enumerate(F.B[3]):
            if abs(u[i])<1e-14: continue
            M=sp.identity(len(F.B[N-3]),format='csr',dtype=complex)
            for q,j in enumerate(o): M=F.ad[N-2+q,j]@M
            Bd=Bd+u[i]/math.sqrt(math.prod(f(o.count(j)) for j in set(o)))*M
        Bd=Bd.toarray(); H+=x*(Bd@Bd.conj().T)
    return H
mineig=lambda M: float(np.linalg.eigvalsh((M+M.conj().T)/2)[0])
def pw(q,l): return math.exp(-l+(q*math.log(l) if q else 0)-math.lgamma(q+1))
t0=time.time()
if PART in ('all','1'):
    # 1 ---- shifted modes on the torus: Gram matrix, coherent norm
    print('1. Gram matrix of the shifted modes, |G_ij - delta_ij| <= sum over g != 0 of |<e_i|t_g|e_j>|')
    for Nphi,asp in ((6,1.0),(9,1.3),(14,1.0)):
        T=Torus(Nphi,asp); R=(np.random.rand(5)*T.a+1j*np.random.rand(5)*T.b); m=T.modes(R,8); G=np.einsum('rmj,rnj->rmn',m.conj(),m); dev=np.abs(G-np.eye(9)).max(0)
        B=np.zeros((9,9)); k=np.arange(-6,7); X,Y=np.meshgrid(k*T.a,k*T.b); r2=(X**2+Y**2).ravel(); x=r2[r2>0]/2
        for i in range(9):
            for j in range(9): B[i,j]=sum((np.exp(-x/2)*x**((i+j-2*q)/2)).sum()/(f(q)*f(i-q)*f(j-q)) for q in range(min(i,j)+1))*math.sqrt(f(i)*f(j))
        kap=(abs(T.psi(R))**2).sum(1); check('Gram N_phi=%d L=%.2f'%(Nphi,T.L),bool((dev<=B+1e-9).all()),'max dev(m<=2) %.1e, bound %.1e; |K_T(R,R)-1|<=%.1e bound %.1e'%(dev[:3,:3].max(),B[:3,:3].max(),abs(kap-1).max(),T.lat(.25)))
if PART in ('all','2'):
    # 2 ---- three particles: V_T^2 = V_T + E_3
    print('2. V_T^2 = V_T + E_3 and |E_3| <= e_3 V_T')
    for Nphi,asp in ((4,1.0),(6,1.0),(9,1.2)):
        T=Torus(Nphi,asp); F=Fock(Nphi,3); V,R,w,v=VT(T,F,26); P=T.psi(R); KT=P@P.conj().T
        m=np.arange(-5,6); fg=np.zeros_like(KT); f1=np.zeros_like(KT); x,y=R.real[:,None],R.imag[:,None]
        for i in m:
            for j in m:                                   # K_T(r,s) = sum_g conj(mu_g(r)) K(r+g,s), psi(r+g) = mu_g(r) psi(r)
                z=(R[:,None]+i*T.a+1j*j*T.b); mu=np.exp(1j*(i*T.a*y/2+2*np.pi*i*T.t[0]-j*T.b*(x+i*T.a)/2-2*np.pi*j*T.t[1]))
                Kg=mu.conj()*np.exp(z*R.conj()[None,:]/2-abs(z)**2/4-abs(R[None,:])**2/4); f1+=Kg; fg+=Kg**3
        check('K_T = image sum N_phi=%d'%Nphi,abs(KT-f1).max()<1e-9)
        f3=KT**3-fg; E3=9*w*w*(v.T@f3@v.conj()); e3=3*2/3*(((lambda s: (1+s)**2-1)(T.lat(1/12))))
        print('   identity error',abs(V@V-V-E3).max()); check('E3 identity N_phi=%d'%Nphi,abs(V@V-V-E3).max()<1e-8)
        s=np.linalg.eigvalsh(V); s=s[s>1e-9]; check('spectrum V_T',abs(s-1).max()<=e3,'rank %d (3 N_phi = %d), |v-1| <= %.2e, bound e_3 = %.2e'%(len(s),3*Nphi,abs(s-1).max(),e3))
if PART in ('all','3'):
    # 3 ---- four particles: the square, blocks moved from the plane
    print('3. N = 4: H_T^2 = H_T + L(C_4) + E_4 + E_3, C_4 = 3 sum_D (-1/3)^D W R_D W^+ transferred from the plane')
    for Nphi,asp in ((4,1.0),(6,1.0),(8,1.0)):
        T=Torus(Nphi,asp); F=Fock(Nphi,4); V,_,_,_=VT(T,F,28); H=lift3(F,V,4); R,w=T.grid(24); m=T.modes(R,20).conj(); cr=[m[:,q,:] for q in range(21)]
        C=np.zeros_like(H)
        for D in range(21):
            v=vecs(F,cr,xi(1,D),4); C+=3*(-1/3)**D*3*w*(4/3)*(v.T@v.conj())
        E=H@H-H-C; kp=1+T.lat(.25); z=T.lat(.125); eH=18*kp*z+2*((1+T.lat(1/12))**2-1)
        check('error of the square N_phi=%d L=%.2f'%(Nphi,T.L),mineig(eH*H-E)>-1e-8 and mineig(eH*H+E)>-1e-8,'||E||=%.2e  smallest e with |E|<=eH: %.2e  bound %.2e'%(np.linalg.norm(E,2),max(-mineig(np.linalg.pinv(np.linalg.cholesky(H+1e-9*np.eye(len(H))))@(s*E)@np.linalg.pinv(np.linalg.cholesky(H+1e-9*np.eye(len(H)))).conj().T) for s in (1,-1)),eH))
if PART in ('all','4'):
    # 4 ---- five particles: transferred price inequality for one block, exact positivity on tiny tori
    print('4. N = 5: W R_D W^+ <= (5/3)/vp_D * average over directions of T_R^+ (1/2) a_S^+2 a_S^2 T_R, |S-R|^2 = 5D/3')
    for Nphi in (4,5):
        T=Torus(Nphi); F=Fock(Nphi,5); R,w=T.grid(20); m=T.modes(R,9).conj(); cr=[m[:,q,:] for q in range(10)]
        for D in (0,1,2,3,5,7):
            v=vecs(F,cr,xi(2,D),5); L=3*w*(5/3)*(v.T@v.conj()); d=math.sqrt(5*D/3); nt=1 if D==0 else 36; RHS=np.zeros_like(L); c0=T.psi(R).conj()
            for k in range(nt):
                c1=T.psi(R+d*np.exp(2j*np.pi*k/nt)).conj(); u=np.ones((len(R),1),complex)
                for N,c in enumerate((c0,c0,c0,c1,c1),1): u=F.create(c,u,N)
                u=u/math.sqrt(12); RHS+=3*w/nt*(5/3)/vp(D)*(u.T@u.conj())
            e=mineig(RHS-L); check('N_phi=%d D=%d'%(Nphi,D),e>-1e-8,'min eig %.1e, ||W R_D W^+|| = %.3f; with the wrong factor 0.5/vp_D: %.1e'%(e,np.linalg.norm(L,2),mineig(.5*RHS-L)))
if PART in ('all','5'):
    # 5 ---- six particles: gain and the local part of C_6
    print('5. N = 6: average over directions of 3 int T_R^+T_S^+T_ST_R <= M(l) C_6^[r] <= M(l) C_6T, r = L/2')
    for Nphi in (4,5):
        T=Torus(Nphi); F=Fock(Nphi,6); R,w=T.grid(16); c0=T.psi(R).conj(); r=T.L/2; Lam=1.5*r*r; one=np.ones((len(R),1),complex)
        base=F.create(c0,F.create(c0,F.create(c0,one,1),2),3)
        def pair(S):
            c=T.psi(S).conj(); return F.create(c,F.create(c,F.create(c,base,4),5),6)/6
        C6r=0; xg,wg=np.polynomial.legendre.leggauss(10)
        for x,wx in zip(xg,wg):
            s=r*(x+1)/2
            for k in range(20):
                u=pair(R+s*np.exp(2j*np.pi*k/20)); C6r=C6r+9*w*(wx*r/2*s/20)*(u.T@u.conj())
        V,_,_,_=VT(T,F,26); H=lift3(F,V,6); C6=0; lam,U=np.linalg.eigh(V)
        n=12; gx=((np.arange(n)+.5)/n); 
        for i in range(n):
            for j in range(n): u=pair(R+gx[i]*T.a+1j*gx[j]*T.b); C6=C6+9*w*(T.a*T.b/(2*math.pi*n*n))*(u.T@u.conj())
        check('C_6^[r] <= C_6T N_phi=%d'%Nphi,mineig(C6-C6r)>-1e-5,'min eig %.1e'%mineig(C6-C6r))
        Pq=[1-sum(pw(j,Lam) for j in range(q+1)) if q<Lam else pw(q+1,Lam) for q in range(60)]
        for l in (0.5,1.5,3.0):
            X=0; d=math.sqrt(2*l/3)
            for k in range(24): u=pair(R+d*np.exp(2j*np.pi*k/24)); X=X+3*w/24*(u.T@u.conj())
            M=max(pw(q,l)/Pq[q] for q in range(60)); check('gain l=%.1f'%l,mineig(M*C6r-X)>-1e-7,'M=%.3f (m(l)=%.3f), min eig %.1e'%(M,max(pw(q,l) for q in range(60)),mineig(M*C6r-X)))
if PART in ('all','7'):
    # 7 ---- wrap-around error of the squares
    print('7. 3 int F^+F = main part (contractions as in the plane) + E_K, |E_K| <= bound (N = 5)')
    def ann(F,co,N): return sum(co[j].conj()*F.ad[N,j].T for j in range(F.m)).toarray()      # c(w), w=sum co_j|j>, on N particles
    for Nphi in (4,5):
        T=Torus(Nphi); F=Fock(Nphi,5); R,w=T.grid(16); m=T.modes(R,4).conj(); T_=[(tuple([]),(0,),1,.7),((),(1,),0,-.4),((1,),(0,1),1,.5),((0,),(0,0),1,-.6),((2,),(1,1),1,.3)]
        k=np.arange(-6,7); X,Y=np.meshgrid(k*T.a,k*T.b); r2=(X**2+Y**2).ravel(); xx=r2[r2>0]/2; z1=T.lat(.25); kp,km=1+z1,1-z1; e3=2*((1+T.lat(1/12))**2-1)
        ep=lambda i,j: sum((np.exp(-xx/2)*xx**((i+j-2*q)/2)).sum()/(f(q)*f(i-q)*f(j-q)) for q in range(min(i,j)+1))*math.sqrt(f(i)*f(j))
        KTt=0; main=0; one=np.eye(len(F.B[1]))
        for r in range(len(R)):
            A={(q,N): ann(F,m[r,q],N) for q in range(5) for N in range(1,6)}
            def word(ms,N):                                # product of annihilators, starting on N particles
                M=np.eye(len(F.B[N])); 
                for q in ms: M=A[q,N]@M; N-=1
                return M
            def Tm(p): return sum(c*word(t,5) for t,c in Tp(p).items())
            G=sum(c*(np.eye(len(F.B[1])) if not I else A[I[0],1].conj().T)@word(J,2)@Tm(p) for I,J,p,c in T_); KTt=KTt+3*w*G.conj().T@G
            for I,J,p,c in T_:
                for I2,J2,p2,c2 in T_:                       # full normal order: c_I c_I'^+ = c_I'^+ c_I + delta
                    P1,P2=word(J+I,2) if len(J+I)<=2 else None,word(J2+I2,2) if len(J2+I2)<=2 else None
                    L_,R_=J+I2,J2+I
                    if len(L_)<=2: main=main+3*w*c*c2*(word(L_,2)@Tm(p)).conj().T@(word(R_,2)@Tm(p2))
                    if I and I2 and I==I2: main=main+3*w*c*c2*(word(J,2)@Tm(p)).conj().T@(word(J2,2)@Tm(p2))
        eH=0
        for I,J,p,c in T_:
            for I2,J2,p2,c2 in T_:
                if I and I2: eH+=abs(c*c2)*ep(I[0],I2[0])*6*kp**2/(vp(p)*math.prod(vp(q) for q in J))
        cV=kp**3/max(1-e3,.5); V,_,_,_=VT(T,F,28); H=lift3(F,V,5); E=KTt-main
        check('E_K N_phi=%d'%Nphi,mineig(eH*H-E)>-1e-8 and mineig(eH*H+E)>-1e-8,'||K_T||=%.2f ||E_K||=%.2e, bound on the coefficient of H: %.2f'%(np.linalg.norm(KTt,2),np.linalg.norm(E,2),eH))
if PART in ('all','6'):
    # 6 ---- spectra
    print('6. Spectrum of H_T: zero modes and lowest non-zero eigenvalue (random twists)')
    low=9
    for N,Ns in ((3,(2,3,4,5,8,12)),(4,(3,4,5,6,8,10)),(5,(4,5,6,7)),(6,(5,6,7))):
        for Nphi in Ns:
            T=Torus(Nphi,1.0+.3*np.random.rand()); F=Fock(Nphi,N); V,_,_,_=VT(T,F,30); e=np.linalg.eigvalsh(lift3(F,V,N)) if N>3 else np.linalg.eigvalsh(V); z=int((abs(e)<1e-8).sum()); g=float(e[z]) if z<len(e) else float('nan')
            exp={0:3 if N%2==0 else 1}.get(Nphi-N); low=min(low,g); ok=(exp is None or exp==z) and g>.05205; check('N=%d N_phi=%d: dimension %d, zero modes %d, smallest non-zero eigenvalue %.3f'%(N,Nphi,len(e),z,g),ok)
print('RESULT illustrate_a '+PART+' '+('PASS' if fails==0 else 'FAIL'))
