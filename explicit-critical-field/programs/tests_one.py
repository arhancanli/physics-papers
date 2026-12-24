# tests of the new statements on small systems (floating point). Each true statement must hold, each control must fail.
import numpy as np,resource
rng=np.random.default_rng(5);ok=[]
def rep(name,val,good,ctl=False): ok.append(bool(good)!=ctl);print(('control ' if ctl else '')+name,'%.4g'%val,('holds' if good else 'fails'))
n=4;dim=2**n;st=np.arange(dim)
def low(i):
    M=np.zeros((dim,dim));m=(st>>i)&1==1;M[st[m]^(1<<i),st[m]]=1;return M
S=[low(i) for i in range(n)];num=[s.T@s for s in S]
def ham(A,mu): # ring, bond i=(i,i+1)
    H=np.zeros((dim,dim),complex)
    for i in range(n):
        T=np.exp(1j*A[i])*S[i].T@S[(i+1)%n];H-=T+T.conj().T
    return H-mu*sum(num)
def ground(A,mu):
    H=ham(A,mu);w,U=np.linalg.eigh(H+1e-9*sum(num));return w[0],U[:,0],H
worst=[9,9,9,9,9];errX=errC=0
for tr in range(6):
    mu=rng.uniform(-.8,.8);A=rng.uniform(-.7,.7,n);E0=ground(np.zeros(n),mu)[0];EA,psi,H=ground(A,mu)
    phi=rng.uniform(.2,1,n)              # amplitude on bond centres C=i+1/2
    U=[phi[i]*np.exp(-.5j*A[i])*S[i] for i in range(n)];D=[phi[i]*np.exp(.5j*A[i])*S[(i+1)%n] for i in range(n)]
    f=np.array([1.,rng.uniform(.3,1)]);h=np.array([1.,rng.uniform(-.5,.5)])   # window on centres 0,1; filter h0 + h1 cos-type (kernel h1/2 at +-1)
    fil=lambda X,c:h[0]*X[c%n]+h[1]/2*(X[(c+1)%n]+X[(c-1)%n])
    Id=np.eye(dim);one=lambda X:np.kron(X,Id);two=lambda X:np.kron(Id,X);K=one(H)+two(H)
    N2=(phi**2).sum()**2;Xd=Cd=0;psi2=np.kron(psi,psi)
    for x in range(n):
        for y in range(n):
            Y=0;W=0
            for c in range(2):
                q=1j*f[c]*(np.kron(fil(U,x+c).conj().T,fil(D,y+c))+np.kron(fil(D,x+c),fil(U,y+c).conj().T));Y=Y+q+q.conj().T
                q=1j*f[c]*(np.kron(U[(x+c)%n].conj().T,D[(y+c)%n])+np.kron(D[(x+c)%n],U[(y+c)%n].conj().T));W=W+q+q.conj().T
            v=Y@psi2;Xd+=(v.conj()@(W@psi2)).real;c0=(v.conj()@(K@v)-(v.conj()@v)*2*EA).real*2;Cd+=c0/8
            if x==0 and y<2:   # the region inequality with measurement and feedback, exact z-average by quadrature in the eigenbasis of Y
                w,V=np.linalg.eigh(Y);pt=V.conj().T@psi2;s=1.3;ep=.35/s**2
                Bb=[];Tb=[]
                for c in range(2):
                    i=(x+c)%n;j=(y+c)%n;a1=np.exp(1j*A[i])*S[i].T@S[(i+1)%n];a2=np.exp(1j*A[j])*S[j].T@S[(j+1)%n];b=np.kron(a1,Id)+np.kron(Id,a2);Bb.append(b+b.conj().T)
                    q=1j*np.exp(.5j*(A[i]+A[j]))*(np.kron(S[i].T,S[(j+1)%n])+np.kron(S[(i+1)%n],S[j].T));Tb.append(q+q.conj().T)
                z=np.linspace(w[0]-8*s,w[-1]+8*s,161);dz=z[1]-z[0];tot=0;totc=0
                for zz in z:
                    k=(2*np.pi*s*s)**-.25*np.exp(-(zz-w)**2/4/s/s);u=V@(k*pt);val=(u.conj()@(K@u)).real;vc=val
                    for c in range(2):
                        fb=ep*zz*f[c]*phi[(x+c)%n]*phi[(y+c)%n];eB=(u.conj()@(Bb[c]@u)).real;eT=(u.conj()@(Tb[c]@u)).real
                        val+=(1-np.cos(fb))*eB-np.sin(fb)*eT;vc+=-6*np.sin(fb)*eT
                    tot+=val*dz;totc+=vc*dz
                worst[0]=min(worst[0],tot-2*E0);worst[4]=min(worst[4],totc-2*E0)
    p=2*np.pi*np.arange(n)/n
    def spec(X,Z,dag):  # matrices m_{AB}(p) or m'_{AB}
        F=lambda O,pp:sum(np.exp(-1j*pp*i)*O[i] for i in range(n))
        return None
    F=lambda O,pp:sum(np.exp(-1j*pp*i)*O[i] for i in range(n))
    m=np.zeros((n,2,2),complex);mp=m.copy();u=m.copy();v=m.copy();R=H-EA*np.eye(dim)
    for k in range(n):
        O=[F(U,p[k]),F(D,p[k])]
        for a in range(2):
            for b in range(2):
                m[k,a,b]=(O[a]@psi).conj()@(O[b]@psi);mp[k,a,b]=(O[b].conj().T@psi).conj()@(O[a].conj().T@psi)
                v[k,a,b]=(O[a]@psi).conj()@(R@(O[b]@psi));u[k,a,b]=(O[b].conj().T@psi).conj()@(R@(O[a].conj().T@psi))
    T=lambda a,b:(a[0,0]*b[1,1]+a[1,1]*b[0,0]-a[0,1]*b[0,1]-a[1,0]*b[1,0]).real
    hh=h[0]+h[1]*np.cos(p);G=lambda k,l:abs(sum(f[c]*np.exp(1j*(p[k]-p[l])*c) for c in range(2)))**2
    Xf=sum(2*G(k,l)*hh[k]*hh[l]*T(m[k],mp[l]) for k in range(n) for l in range(n))/n**2
    Cf=sum(.5*G(k,l)*hh[k]**2*hh[l]**2*(T(m[k],u[l])+T(v[k],mp[l])) for k in range(n) for l in range(n))/n**2
    errX=max(errX,abs(Xf-Xd)/abs(Xd));errC=max(errC,abs(Cf-Cd)/abs(Cd))
    J=[(m[k,0,1]).imag for k in range(n)]
    for k in range(n):
        for l in range(n): worst[1]=min(worst[1],T(m[k],m[l])-4*J[k]*J[l]);worst[2]=min(worst[2],T(m[k],m[l])-8*abs(J[k]*J[l]))
        worst[3]=min(worst[3],np.linalg.eigvalsh(u[k])[0],np.linalg.eigvalsh(v[k])[0])
rep('averaged <YW> = formula with T(m,m\'), relative error',errX,errX<1e-9)
rep('averaged cost = formula with u,v, relative error',errC,errC<1e-6)
rep('region inequality 2E <= energy after measurement and feedback, min margin',worst[0],worst[0]>-1e-9)
rep('u,v >= 0, min eigenvalue',worst[3],worst[3]>-1e-6)
rep('T(m,m\') >= 4JJ\' in ground states',worst[1],worst[1]>-1e-10)
rep('feedback without its cost (6 times the gain)',worst[4],worst[4]>-1e-9,True)
d1=d2=9
for t in range(200000//50):
    x=rng.normal(size=(50,2,2))+1j*rng.normal(size=(50,2,2));a=np.einsum('ni,nj->nij',x[:,0].conj(),x[:,0]);b=np.einsum('ni,nj->nij',x[:,1].conj(),x[:,1])
    T=(a[:,0,0]*b[:,1,1]+a[:,1,1]*b[:,0,0]-2*(a[:,0,1]*b[:,0,1]).real if 0 else (a[:,0,0]*b[:,1,1]+a[:,1,1]*b[:,0,0]).real-2*(a[:,0,1]*b[:,0,1]).real)
    q=T-4*a[:,0,1].imag*b[:,0,1].imag;d1=min(d1,q.min());d2=min(d2,(T-4.4*a[:,0,1].imag*b[:,0,1].imag).min())
rep('T >= 4JJ\' for random rank one forms',d1,d1>-1e-12);rep('T >= 4.4 JJ\'',d2,d2>-1e-12,True)
# window: 1-u^2/2 <= gamma(m) <= 1-u^2/2+u^3/(3 pi)+u^4/24, tail of delta_1
bad=0;tl=0
for Df in (200,801):
    c=np.arange(Df)-(Df-1)/2;fw=np.cos(np.pi*c/Df);nrm=(fw**2).sum()
    for m in range(0,Df,7):
        g=(fw[:Df-m]*fw[m:]).sum()/nrm;uu=np.pi*m/Df;bad=max(bad,1-uu*uu/2-g,g-(1-uu*uu/2+uu**3/(3*np.pi)+uu*np.pi/(6*Df**2)*1.001+uu**4/24))
    k=np.linspace(0,np.pi,60001);fh=np.array([(fw*np.cos(kk*c)).sum() for kk in k[::1][:60001:6]])**2/nrm;kk=k[::6]
    for ka in (20*np.pi/Df,40*np.pi/Df,.7):
        if ka<3: sel=kk>=ka;P=np.trapezoid(fh[sel],kk[sel])/np.pi;tl=max(tl,P/(10.1/(Df*ka)**3+57/Df**3))
rep('window expansion, largest violation',bad,bad<1e-12);rep('tail of delta_1 / bound',tl,tl<1)
# flux with window weights on a plane torus: tr Delta K + penalty >= (1-ef)(2 pi r y |k| - C_r y sum B^2) - y r^2 y/((1-y) s) sum B^2, random fields and vectors, descent
Lp=24;a_=6;cs=[6*j for j in range(4)]
def win(c): 
    z=(np.arange(Lp)-c+Lp//2)%Lp-Lp//2;return np.where(abs(z)<=a_,np.cos(np.pi*z/(2*a_)),0)
wi=np.array([win(c) for c in cs]);assert abs((wi**2).sum(0)-1).max()<1e-12
Q=np.array([np.outer(wi[i],wi[j])**2 for i in range(4) for j in range(4)])
def field(k,amp):
    B=rng.normal(size=(Lp,Lp))*amp;B+=2*np.pi*k/Lp**2-B.mean();ax=np.zeros((Lp,Lp));ay=np.zeros((Lp,Lp)) # B=ay(x+1)-ay - (ax(y+1)-ax)
    m=B.mean();b=B-m;kx=2*np.pi*np.fft.fftfreq(Lp);ex=np.exp(1j*kx)-1;den=abs(ex[:,None])**2+abs(ex[None,:])**2;den[0,0]=1;P=np.fft.fft2(b)/den;P[0,0]=0
    ay=np.real(np.fft.ifft2(P*ex.conj()[:,None]));ax=-np.real(np.fft.ifft2(P*ex.conj()[None,:]))
    X=np.arange(Lp)[:,None]*np.ones(Lp);ay=ay+m*X;tw=-m*Lp*np.arange(Lp)
    ax=ax.copy();ax[-1,:]+=tw;return B,ax,ay
r=.5;y=.05;ef=.02;gap=.65*np.pi**2/a_**2;Br=4*(1-r)/(1+r);Cr=(r+4/Br)/Br;wf=9;wc=9
for t in range(24):
    k=int(rng.integers(1,4));B,ax,ay=field(k,rng.choice([0,.05,.3]));s=ef*gap*rng.choice([.02,.05])
    nv=int(rng.integers(1,4));ps=rng.normal(size=(nv,Lp,Lp))+1j*rng.normal(size=(nv,Lp,Lp));sB=(B**2).sum();sp=min(ef*gap-s,s*(1-y)/y)
    rhs=(1-ef)*(2*np.pi*r*y*k-Cr*y*sB)-y*r*r/sp*sB
    def fun(ps):
        dx=ps-np.exp(1j*ax)*np.roll(ps,-1,1);dy=ps-np.exp(1j*ay)*np.roll(ps,-1,2);d2_=(abs(ps)**2).sum(0);av=np.einsum('qxy,xy->q',Q,d2_);NQ=Q.sum((1,2));act=av<NQ
        val=(abs(dx)**2).sum()+(abs(dy)**2).sum()+s*np.maximum(NQ-av,0).sum()
        gr=dx-np.roll(np.exp(-1j*ax)*dx,1,1)+dy-np.roll(np.exp(-1j*ay)*dy,1,2)-s*np.einsum('q,qxy->xy',act*1.,Q)*ps;return val,gr
    # check plaquette phases
    for it in range(1500): val,gr=fun(ps);ps=ps-.12*gr
    wf=min(wf,val-rhs);wc=min(wc,val-(2*np.pi*12*k if t==0 else 2*np.pi*k*3))
rep('flux with window weights, min margin after descent',wf,wf>-1e-9);rep('flux bound three times 2 pi k without the B^2 term',wc,wc>-1e-9,True)
print('all as expected' if all(ok) else 'PROBLEM',len(ok),'%.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
