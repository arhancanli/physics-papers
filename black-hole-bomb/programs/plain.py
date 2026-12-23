"""Plain numbers without error bounds (mpmath, 60 digits), written separately from programs W and F.  Angular: tridiagonal matrix in
associated Legendre functions.  Radial: first-order system D R'=Pi, D Pi'=-U R; Frobenius data at r+, exponential data at r0 from the
asymptotic series, both carried to a match point by Taylor steps.  usage: plain.py a,mu,m ... | cloud,a,mu0"""
import sys
from mpmath import mp, mpf, mpc, sqrt, exp, log, matrix
mp.dps=60; J=mpc(0,1)
def angular(c2,m,K=24):
    q=lambda l:mpf(l*l-m*m)/(4*l*l-1); ls=[m+2*i for i in range(K)]
    def det(x):   # ratio form: x solves d_0-x = e_0^2/(d_1-x- e_1^2/(...))
        t=mpc(0)
        for l in reversed(ls[1:]): t=c2*c2*q(l-1)*q(l)/(l*(l+1)-c2*(q(l)+q(l+1))-x-t)
        return m*(m+1)-c2*(q(m)+q(m+1))-t
    x=mpc(m*(m+1))
    for _ in range(200):
        y=det(x)
        if abs(y-x)<mpf(10)**(-mp.dps+5): return y
        x=y
    raise ArithmeticError
def setup(a,mu,w,m):
    b=sqrt(1-a*a); k=sqrt(mu*mu-w*w); L=angular(a*a*(w*w-mu*mu),m); chi=(2*w*w-mu*mu)/k; rp=1+b
    U=[a**4*w*w+a*a*m*m-a*a*(a*a*w*w+L), -4*a*m*w+2*(a*a*w*w+L), 2*a*a*w*w-mu*mu*a*a-(a*a*w*w+L), 2*mu*mu, w*w-mu*mu]
    return b,k,L,chi,rp,U
def sh(p,s):
    p=list(p)
    for i in range(len(p)-1):
        for j in range(len(p)-2,i-1,-1): p[j]+=s*p[j+1]
    return p
def taylor(R,P,r,dr,U,De,N=None):
    d=sh(De,r); u=sh(U,r); Rc=[R]; Pc=[P]; N=N or 400
    dr=mpc(dr); pw=mpf(1); S=R; T=P; tol=mpf(10)**(-mp.dps-2)
    for n in range(1,N):
        x=Pc[n-1]; y=mpc(0)
        for i in range(min(n,5)): y-=u[i]*Rc[n-1-i]
        for i in (1,2):
            if n-i>=1: x-=d[i]*(n-i)*Rc[n-i]; y-=d[i]*(n-i)*Pc[n-i]
        Rc.append(x/(n*d[0])); Pc.append(y/(n*d[0])); pw*=dr
        s1=Rc[n]*pw; s2=Pc[n]*pw; S+=s1; T+=s2
        if abs(s1)<tol*abs(S) and abs(s2)<tol*abs(T) and n>12: return S,T
    raise ArithmeticError('taylor')
def horizon(a,b,w,m,U,rp,y):
    d=2*b; s=(2*rp*w-a*m)/d; u=sh(U,rp); u[0]=(2*rp*w-a*m)**2; g=[mpc(1)]; S=mpc(1); T=-J*s; yp=mpf(1)
    # R=y^(-is) sum g_n y^n ;  theta^2-form: (y+d) theta[(y+d) theta R] + U R=0 (D d/dr=(y+d) theta)
    for n in range(1,2000):
        e=lambda j:j-J*s; t=mpc(0)
        # (y+d)th((y+d)th) = (y+d)^2 th^2 + (y+d) y th = d^2 th^2 + y(2d th^2+d th)+y^2(th^2+th)
        t+=g[n-1]*(2*d*e(n-1)**2+d*e(n-1)+u[1])
        if n>1: t+=g[n-2]*(e(n-2)**2+e(n-2)+u[2])
        if n>2: t+=g[n-3]*u[3]
        if n>3: t+=g[n-4]*u[4]
        g.append(-t/(d*d*e(n)**2+u[0])); yp*=y; z=g[n]*yp; S+=z; T+=z*e(n)
        if n>8 and abs(z)*n<mpf(10)**(-mp.dps-2)*abs(S): return S,T*(y+d)      # R, D R' without y^(-is)
    raise ArithmeticError('frob')
def decaying(a,k,chi,U,De,digits,r0):
    be=chi-1
    D2=[mpc(0)]*5
    for i in range(3):
        for j in range(3): D2[i+j]+=De[i]*De[j]
    DD=[De[0]*De[1],De[1]*De[1]+2*De[0]*De[2],3*De[1]*De[2],2*De[2]*De[2]]   # D D'
    c=[mpc(1)]; S=mpc(1); T=be; best=None; ri=1/r0; p=mpf(1)
    for n in range(1,5000):
        t=mpc(0)      # coefficient of r^(4-n-1)=r^(3-n) after R=e^(-kr) r^be sum c_j r^-j
        q=3-n
        for j in range(max(0,n-7),n):
            h=be-j
            i=q+j
            if 0<=i<=4: t+=c[j]*(D2[i]*k*k+U[i])
            if 0<=i<=3: t+=c[j]*(-k)*DD[i]
            if 0<=i+1<=4: t+=c[j]*D2[i+1]*(-2*k*h)
            if 0<=i+1<=3: t+=c[j]*DD[i+1]*h
            if 0<=i+2<=4: t+=c[j]*D2[i+2]*h*(h-1)
        c.append(-t/(2*k*n)); p*=ri; z=c[n]*p; S+=z; T+=z*(be-n)
        if n>5 and abs(z)<mpf(10)**(-digits-6)*abs(S): break
        if n>20 and abs(z)>abs(c[n-1]*p*r0): raise ArithmeticError('asym')
    Dv=De[0]+De[1]*r0+De[2]*r0*r0
    return r0,S,Dv*(-k*S+T*ri)
def path(rp,ym,r0,f=mpf('0.62')):
    ys=[r0-rp]
    while ys[-1]*f>ym: ys.append(ys[-1]*f)
    ys.append(ym); return ys
def far(a,mu,w,m,digits): return mpf(int((digits+10)*2.302585/(2*abs(sqrt(mu*mu-w*w))))+15)
def W(a,mu,w,m,digits,r0,nodes=False):
    b,k,L,chi,rp,U=setup(a,mu,w,m); De=[a*a,mpf(-2),mpf(1)]; r0,R,P=decaying(a,k,chi,U,De,digits,r0); ym=b/2; ys=path(rp,ym,r0); sg=[]
    for i in range(len(ys)-1):
        R,P=taylor(R,P,rp+ys[i],ys[i+1]-ys[i],U,De)
        if nodes: sg.append(R/abs(R))
    H,Q=horizon(a,b,w,m,U,rp,ym); v=R*Q-P*H      # analytic in w (r0 fixed, factors e^(-k r0) r0^(chi-1), ym^(-i sigma) dropped)
    return (v,sg) if nodes else v
def root(f,x0,h,tol):
    x1=x0+h; f0,f1=f(x0),f(x1)
    for _ in range(40):
        x2=x1-f1*(x1-x0)/(f1-f0); x0,f0,x1=x1,f1,x2
        if abs(x1-x0)<tol: return x1
        f1=f(x1)
    raise ArithmeticError('root')
def mode(a,mu,m=1,g=None,digits=50):
    a,mu=mpf(a),mpf(mu); g=g or mu*(1-mu*mu/(2*(m+1)**2)-mu**4*mpf('.13' if m==1 else '.03'))
    s=mp.dps; mp.dps=32; r0=far(a,mu,mpc(g),m,24); w=root(lambda z:W(a,mu,z,m,24,r0),mpc(g),min(mpf('1e-7'),mu**5/50),min(mpf('1e-16'),mu**12)); mp.dps=s
    r0=far(a,mu,mpc(w),m,digits); return root(lambda z:W(a,mu,z,m,digits,r0),mpc(w),mpf('1e-15'),mpf(10)**(-digits+8))
if __name__=='__main__':
    import time
    for s in sys.argv[1:]:
        t=time.time(); v=s.split(',')
        if v[0]=='cloud':
            a=mpf(v[1]); O=a/(2*(1+sqrt(1-a*a))); r0=far(a,mpf(v[2]),O,1,45); mu=root(lambda u:W(a,u,mpc(O),1,45,r0).real,mpf(v[2]),mpf('1e-6'),mpf('1e-36'))
            x,sg=W(a,mu,mpc(O),1,45,r0,True); k=sqrt(mu*mu-O*O)
            print('cloud a=%s mu_c=%s residual %s nu=%s sign changes of real R on the grid: %d of %d'%(v[1],mp.nstr(mu,32),mp.nstr(abs(x),3),mp.nstr((2*O*O-mu*mu)/k,8),sum(1 for i in range(1,len(sg)) if (sg[i].real>0)!=(sg[i-1].real>0)),len(sg)),'%.0fs'%(time.time()-t),flush=True); continue
        a,mu,m=v[0],v[1],int(v[2]); z=mode(a,mu,m); k=sqrt(mpf(mu)**2-z*z)
        print('a=%s mu=%s l=m=%d Re %s Im %s nu=%s'%(a,mu,m,mp.nstr(z.real,34),mp.nstr(z.imag,26),mp.nstr((2*z*z-mpf(mu)**2)/k,8)),'%.0fs'%(time.time()-t),flush=True)
