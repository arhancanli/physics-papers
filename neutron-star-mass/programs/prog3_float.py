# Program 3: floating point, no error bounds (mpmath, 24 digits, Taylor series of order 20 with its own recurrences).
# Independent variable: ln(rest-mass density) in every polytropic piece, p in the causal core; state u=r^2, w=m/r^3; units 2.7e14 g/cm^3, G=c=1.
# Written in the first internal review, without the code of programs 1 and 2.   usage: prog3_float.py table | cores | figure
# Published data: Read, Lackey, Owen, Friedman, Phys. Rev. D 79, 124032, Table II (crust) and Table III (cores); p/c^2 in g/cm^3
import mpmath as mp
mp.mp.dps=24; mpf=mp.mpf; pi=mp.pi; N=20
cc=mpf('2.99792458e10'); GMs=mpf('1.32712440018e26'); G=mpf('6.67430e-8'); RU=mpf('2.7e14')
MSUN=cc**3/(GMs*mp.sqrt(G*RU)); KM=cc/mp.sqrt(G*RU)/10**5
# published: Read, Lackey, Owen, Friedman, arXiv:0812.2163, Table II (crust) and Table III (cores); p/c^2 in g/cm^3
CR_K=mpf('6.80110e-9'); CR_G=[mpf(s) for s in ('1.58425','1.28733','0.62223','1.35692')]; CR_R=[mpf(s) for s in ('2.44034e7','3.78358e11','2.62780e12')]
CORE=dict(SLy=('34.384','3.005','2.988','2.851'),FPS=('34.283','2.985','2.863','2.600'),WFF1=('34.031','2.519','3.791','3.660'),AP4=('34.269','2.830','3.445','3.348'),MPA1=('34.495','3.446','3.572','2.887'),MS1=('34.858','3.224','3.033','1.325'),ENG=('34.437','3.514','3.130','3.168'))
class Eos:
    def __init__(s,rho0,core=CORE['SLy'],slope=1,eta=0,stiff=True): # rho0 = rest-mass density (units RU) where the causal core starts
        g=list(CR_G); K=[CR_K*RU**(g[0]-1)*(1+mpf(eta))]; R=[x/RU for x in CR_R]
        for i in range(3): K.append(K[-1]*R[i]**(g[i]-g[i+1]))
        r1=mpf(10)**mpf('14.7')/RU; r2=mpf(10)**15/RU; G1,G2,G3=map(mpf,core[1:]); k1=mpf(10)**mpf(core[0])/cc**2/RU/r1**G1*(1+mpf(eta))
        R.append((K[3]/k1)**(1/(G1-g[3]))); K.append(k1); g.append(G1); R.append(r1); K.append(k1*r1**(G1-G2)); g.append(G2); R.append(r2); K.append(K[-1]*r2**(G2-G3)); g.append(G3)
        a=[mpf(0)]
        for i in range(6): a.append(a[-1]+K[i]*R[i]**(g[i]-1)/(g[i]-1)-K[i+1]*R[i]**(g[i+1]-1)/(g[i+1]-1))
        s.K,s.g,s.a,s.R=K,g,a,R; s.sl=mpf(slope)
        if rho0 is None: s.n=6; s.rho0=mpf('inf'); s.p0=mpf('inf'); s.stiff=False; return
        s.rho0=mpf(rho0); s.n=sum(1 for x in R if x<s.rho0); n=s.n; s.p0=K[n]*s.rho0**g[n]; s.e0=(1+a[n])*s.rho0+s.p0/(g[n]-1); s.stiff=stiff
    def piece(s,rho): return sum(1 for x in s.R[:s.n] if x<rho)
    def pe(s,i,rho): p=s.K[i]*rho**s.g[i]; return p,(1+s.a[i])*rho+p/(s.g[i]-1)
    def rho_of_p(s,p):
        for i in range(s.n+1):
            if i==s.n or p<=s.K[i]*s.R[i]**s.g[i]: return i,(p/s.K[i])**(1/s.g[i])
class Bare: # no crust: eps = 1 + slope*p
    def __init__(s,slope=1): s.sl=mpf(slope); s.p0=mpf(0); s.e0=mpf(1); s.n=-1; s.stiff=True
def series(E,i,q): # Taylor coefficients in t (outward) of p, eps, -dp/dt.  i=None: q=p, p=q-t;  else q=rho, ln rho = ln q - t
    if i is None:
        p=[q,mpf(-1)]+[mpf(0)]*(N-1); e=[E.e0+E.sl*(q-E.p0),-E.sl]+[mpf(0)]*(N-1); f=[mpf(1)]+[mpf(0)]*N; return p,e,f
    P,_=E.pe(i,q); g=E.g[i]; A=(1+E.a[i])*q; p=[];e=[]; x=P; y=A
    for k in range(N+1): p.append(x); e.append(y+x/(g-1)); x=-x*g/(k+1); y=-y/(k+1)
    return p,e,[g*z for z in p]
def coef(p,e,f,u0,w0,centre): # u' = 2 f (1-2uw)/((eps+p)(w+4 pi p)),  2 u w' = (4 pi eps - 3 w) u'
    u=[u0];w=[w0]; C=[a+b for a,b in zip(e,p)]; four=4*pi; D=[];F=[]
    for k in range(N):
        b=(1 if k==0 else 0)-2*mp.fsum(u[j]*w[k-j] for j in range(k+1)); D.append((b,))
        num=2*mp.fsum(f[j]*D[k-j][0] for j in range(k+1)); q=[w[j]+four*p[j] for j in range(k+1)]
        den=[mp.fsum(C[j]*q[l-j] for j in range(l+1)) for l in ((k,) if k else (0,))]; F.append(den[0]) # (eps+p)(w+4 pi p)
        up=(num-mp.fsum(F[j]*(k-j+1)*u[k-j+1] for j in range(1,k+1)))/F[0]; u.append(up/(k+1))
        s=lambda j:four*e[j]-3*w[j]
        if centre: # w_{k+1} from order k+1 of 2 u w' = s u'
            n=k+1; r=four*e[n]*u[1]+mp.fsum(s(j)*(n-j+1)*u[n-j+1] for j in range(1,n))-2*mp.fsum(u[j]*(n-j+1)*w[n-j+1] for j in range(2,n+1)); w.append(r/(u[1]*(2*n+3)))
        else:
            r=mp.fsum(s(j)*(k-j+1)*u[k-j+1] for j in range(k+1))-2*mp.fsum(u[j]*(k-j+1)*w[k-j+1] for j in range(1,k+1)); w.append(r/(2*u[0]*(k+1)))
    return u,w
def ev(c,t):
    s=mpf(0)
    for x in reversed(c): s=s*t+x
    return s
TOL=mpf(10)**-18
def star(E,pc,prof=None):
    """returns M,R,(u,w at end). prof: list receiving (m,r,p)"""
    pc=mpf(pc); st=E.stiff and pc>E.p0; i=None
    if st: q=pc; p,e=pc,E.e0+E.sl*(pc-E.p0)
    else: i,q=E.rho_of_p(pc); p,e=E.pe(i,q)
    u,w=mpf(0),4*pi/3*e; first=True; RE=mpf(10)**-10/RU
    while True:
        P,EE,F=series(E,i,q); U,W=coef(P,EE,F,u,w,first)
        h=min((TOL*abs(c[0] if c[0]!=0 else c[1])/max(abs(c[-1]),abs(c[-2]),mpf(10)**-300))**(mpf(1)/N) for c in (U,W))
        lim=(q-E.p0) if i is None else mp.log(q/(E.R[i-1] if i>0 else RE)); last=h>=lim
        if last: h=lim
        u,w=ev(U,h),ev(W,h); first=False
        q=(q-h) if i is None else q*mp.exp(-h)
        if prof is not None: r=mp.sqrt(u); prof.append((w*u*r,r,ev(P,h)))
        if last:
            if i is None:
                if E.n<0: break
                i=E.n; q=E.rho0
            elif i==0: break
            else: i-=1; q=E.R[i]
    r=mp.sqrt(u); m=w*u*r
    if E.n>=0: # below 1e-10 g/cm^3: h_cut = Gamma/(Gamma-1) p/rho; 1/R = 1/r - h_cut/m (vacuum limit)
        p,_=E.pe(0,RE); hc=E.g[0]/(E.g[0]-1)*p/RE; r=1/(1/r-hc/m*(1-2*m/r))
    return m,r
def argmax(E,a,b,n=40): # golden section then parabola refinement on ln p
    f=lambda x:star(E,mp.exp(x))[0]; g=(mp.sqrt(5)-1)/2; a,b=mp.log(mpf(a)),mp.log(mpf(b)); c,d=b-g*(b-a),a+g*(b-a); fc,fd=f(c),f(d)
    for _ in range(n):
        if fc>fd: b,d,fd=d,c,fc; c=b-g*(b-a); fc=f(c)
        else: a,c,fc=c,d,fd; d=a+g*(b-a); fd=f(d)
        if b-a<1e-4: break
    x=(a+b)/2; h=mpf('1e-4')
    for _ in range(4):
        y=[f(x-h),f(x),f(x+h)]; x=x-h*(y[2]-y[0])/(y[2]-2*y[1]+y[0])/2; h=max(h/30,mpf('1e-7'))
    pc=mp.exp(x); return (pc,)+star(E,pc)

def at_energy(f,core): # equation of state whose causal core starts at energy density f
    f=mpf(f); a,b=f*mpf('.7'),f
    for _ in range(75):
        c=(a+b)/2
        if Eos(c,core).e0<f: a=c
        else: b=c
    return Eos(b,core)
def radius(E,f,M):
    a,b=E.p0*mpf('1.0001'),mpf('1.6')*mpf(f)
    for _ in range(38):
        c=(a+b)/2
        if star(E,c)[0]*MSUN<M: a=c
        else: b=c
    return star(E,b)[1]*KM
if __name__=='__main__':
    import sys; n=mp.nstr
    if sys.argv[1]=='table':
        pc,m,r=argmax(Bare(),1.5,2.7); C=m; print("bare eps=1+p : C",n(m,13),"p_c",n(pc,8),"M/R",n(m/r,8)); pc,m,r=argmax(Bare(3),.8,2); print("bare eps=1+3p: C",n(m,10))
        for f in ('1','1.5','2'):
            E=at_energy(f,CORE['SLy']); g=mpf(f); pc,m,r=argmax(E,g*mpf('1.6'),g*mpf('2.4')); print("rho0",f,"no crust",n(C/mp.sqrt(g)*MSUN,6),"SLy crust",n(m*MSUN,8),"R",n(r*KM,7),"R(1.4)",n(radius(E,f,mpf('1.4')),7),"R(2.0)",n(radius(E,f,2),7),flush=True)
        g=mpf('4.6')/mpf('2.7'); E=at_energy(g,CORE['SLy']); print("rho0 4.6e14 g/cm^3: SLy crust",n(argmax(E,g*mpf('1.6'),g*mpf('2.4'))[1]*MSUN,5))
    elif sys.argv[1]=='figure': # the curves of Figure 1; 'fit' is the full SLy fit with its three core pieces, without a causal core
        for name,f,lo,hi,k in (('rho0=1','1','.05','3.2',34),('rho0=1.5','1.5','.09','4.8',34),('rho0=2','2','.15','6.4',34),('fit',None,'.10','6.4',30)):
            E=at_energy(f,CORE['SLy']) if f else Eos(None)
            for j in range(k): pc=mpf(lo)*(mpf(hi)/mpf(lo))**(mpf(j)/(k-1)); m,r=star(E,pc); print("curve",name,"p_c",n(pc,14),"R",n(r*KM,9),"M",n(m*MSUN,9),flush=True)
    else:
        for f in ('1','2'):
            for c in CORE: E=at_energy(f,CORE[c]); g=mpf(f); pc,m,r=argmax(E,g*mpf('1.5'),g*mpf('2.5')); print("rho0",f,c,"M_max",n(m*MSUN,8),*(("R(2.0)",n(radius(E,f,2),7)) if f=='2' else ()),flush=True)
    print("RESULT prog3",sys.argv[1],"OK")
