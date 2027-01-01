#!/usr/bin/env python3
"""Program 1: line integrals along Fermi lines (T = 0). Units a = 1, hbar = 1, energies in t. No grid in the Brillouin zone, no histogram.
For every closed line: A = enclosed area, V1 = loop v dl, D = loop dl/v. C = V1 D/(4 pi A), F = <1/G^2>_v/<1/G>_v^2."""
import numpy as np, resource
pi=np.pi
class Band:
    # eps = -2(cx+cy) - 4 t1 cx cy - 2 t2 (c2x+c2y) - 2 tz cos(x/2)cos(y/2)cos(z/2)(cx-cy)^2 + q (cx-cy)^2, t = 1
    def __init__(s,t1,t2=0.,tz=0.,q=0.): s.p=(t1,t2,tz,q)
    def e(s,x,y,z=0.):
        t1,t2,tz,q=s.p; cx,cy=np.cos(x),np.cos(y); d=(cx-cy)**2
        return -2*(cx+cy)-4*t1*cx*cy-2*t2*(np.cos(2*x)+np.cos(2*y))+(q-2*tz*np.cos(x/2)*np.cos(y/2)*np.cos(z/2))*d
    def grad(s,x,y,z=0.):
        t1,t2,tz,q=s.p; cx,cy,sx,sy=np.cos(x),np.cos(y),np.sin(x),np.sin(y); w=cx-cy
        h=-2*tz*np.cos(z/2); ux,uy=np.cos(x/2),np.cos(y/2); k=q+h*ux*uy
        gx=2*sx+4*t1*sx*cy+4*t2*np.sin(2*x)-2*k*w*sx-.5*h*np.sin(x/2)*uy*w*w
        gy=2*sy+4*t1*cx*sy+4*t2*np.sin(2*y)+2*k*w*sy-.5*h*ux*np.sin(y/2)*w*w
        return gx,gy
    def saddle(s): return float(s.e(pi,0.))
def line(b,mu,z=0.,n=4000,strict=True):
    """closed line round (0,0) if mu is below the saddle point energy, else round (pi,pi)"""
    el=mu<b.saddle(); c=0. if el else pi; sg=1 if el else -1; ph=(np.arange(n)+.5)*2*pi/n; u,w=np.cos(ph),np.sin(ph)
    lo=np.zeros(n); hi=pi/np.maximum(abs(u),abs(w)); assert not strict or ((sg*(b.e(c+hi*u,c+hi*w,z)-mu)>0).all() and sg*(b.e(c,c,z)-mu)<0)
    for _ in range(55):
        m=(lo+hi)/2; out=sg*(b.e(c+m*u,c+m*w,z)-mu)>0; hi=np.where(out,m,hi); lo=np.where(out,lo,m)
    gx,gy=b.grad(c+lo*u,c+lo*w,z); v=np.hypot(gx,gy); dl=lo*2*pi/n*v/abs(gx*u+gy*w)
    return dict(el=el,ph=ph,r=lo,v=v,dl=dl,A=np.sum(lo*lo)*pi/n,gx=sg*gx,gy=sg*gy)
def sheets(bs,mu,nz=1,n=4000,strict=True):
    return [[line(b,mu,z,n,strict) for z in (np.arange(nz)+.5)*2*pi/nz] for b in bs]
def filling(S):   # electrons per layer
    return np.mean([np.mean([l["A"]/(2*pi**2) if l["el"] else 2-l["A"]/(2*pi**2) for l in s]) for s in S])
def solve(bs,ne,nz=1,n=800):
    a,b=-2.4,1.0
    for _ in range(45):
        m=(a+b)/2
        if filling(sheets(bs,m,nz,n,False))<ne: a=m   # the final line is found again with strict checks
        else: b=m
    return (a+b)/2
def mean(S,f): return np.mean([np.mean([np.sum(f(l)) for l in s]) for s in S])
def C_of(S,n): return mean(S,lambda l:l["v"]*l["dl"])*mean(S,lambda l:l["dl"]/l["v"])/(8*pi**3*n)
def enclosed(S): return mean(S,lambda l:l["A"]/(2*pi**2))
def iso(S): return np.mean([np.mean([l["dl"].sum() for l in s]) for s in S])**2/(4*pi*mean(S,lambda l:l["A"]))
def F_of(S,G):
    w=mean(S,lambda l:l["v"]*l["dl"]); return mean(S,lambda l:l["v"]*l["dl"]/G(l)**2)*w/mean(S,lambda l:l["v"]*l["dl"]/G(l))**2
def cosrate(R,nu): return lambda l:1+R*abs(np.cos(2*l["ph"]))**nu
def show(name,bs,ne,n,nz=1):
    mu=solve(bs,ne,nz); S=sheets(bs,mu,nz); F=max(F_of(S,cosrate(R,nu)) for R in(1,2,4,7.34) for nu in(2,12))
    c=C_of(S,n); print("%-34s %-22s enclosed %.3f  C %.3f  L2/4piA %.3f  largest F in the scan %.3f"%(name,"/".join("round (0,0)" if s[0]["el"] else "round (pi,pi)" for s in S),enclosed(S),c,iso(S),F)); return c,F
if __name__=="__main__":
    out={}
    print("== controls of the program")
    for s in(1.2,3.,4.,8.):   # |kx|^s+|ky|^s: known in closed form
        x=(np.arange(200000)+.5)/200000*pi/2; r=(np.cos(x)**s+np.sin(x)**s)**(-1/s); kx,ky=r*np.cos(x),r*np.sin(x); gx,gy=s*kx**(s-1),s*ky**(s-1); v=np.hypot(gx,gy); dl=r*v/(gx*np.cos(x)+gy*np.sin(x))
        c=4*np.sum(v*dl)*4*np.sum(dl/v)/(4*pi*4*np.sum(r*r)/2)*(pi/2/200000); ex=4*(s-1)/(s*s*np.sin(pi/s)); print("superellipse s=%.1f: %.5f, closed form %.5f"%(s,c,ex)); assert abs(c-ex)<2e-3
    print("== rows: C with the carrier number n used in the source")
    for nm,b,p in(("LSCO .26, shape of 2205.04030",Band(-.17),.26),("LSCO .26, shape of 1804.08019",Band(-.12,.06,.07),.26),("LSCO .26, shape of 2011.13054",Band(-.1364,.0682,.0651),.26),("Nd-LSCO .24, shape of 2011.13054",Band(-.1364,.0682,.0651),.24)): out[nm]=show(nm,[b],1-p,1-p,8)
    out["Bi2201"]=show("Bi2201 .40, shape of 2012.12947",[Band(-.1/.36,.1)],.60,.60); out["Bi2201c"]=show("Bi2201 .40, second sample there",[Band(-.1/.37,.036/.37)],.60,.60); show("Bi2201 .40, shape of 2011.13054",[Band(-.1364,.0682)],.60,.60)
    for t1,t2 in((-.3,.1),(-.3,.05),(-.3,0.),(-.25,.05),(-.25,0.),(-.2,.05)): out["Bi2212",t1,t2]=show("Bi2212 .23, t'=%.2f t''=%.2f"%(t1,t2),[Band(t1,t2,0,.075),Band(t1,t2,0,-.075)],.77,.77)
    for r in(.15,.25,.35,.45):
        for x in(.15,.17): out["e",r,x]=show("electron-doped t'/t=-%.2f x=%.2f"%(r,x),[Band(-r,r/2)],1+x,1-x)
    k=.211*2.76*3.78**2/(7.61996*.76); S=sheets([Band(-.17)],solve([Band(-.17)],.76)); c=C_of(S,.76); print("2205.04030, p=.24: C from its printed K, m, n %.3f, from the line %.3f"%(k,c)); assert abs(k-c)<.02
    print("== Nd-LSCO .24 with band and rates as printed in 2011.13054 (t=160 meV, a=3.75 A, layer distance 6.6 A)")
    hb,e,me,kB=1.054571817e-34,1.602176634e-19,9.1093837e-31,1.380649e-23; a=3.75e-10; d=6.6e-10; t=.160*e
    S=sheets([Band(-.1364,.0682,.0651)],-.8243,24); n=filling(S); D=mean(S,lambda l:l["dl"]/l["v"]); V1=mean(S,lambda l:l["v"]*l["dl"]); m=hb*hb*D/(2*pi*a*a*t); c=C_of(S,n)
    AA=np.array([l["A"] for l in S[0]]); print("n %.4f  m*/m0 %.2f  C %.3f  spread of A along kz %.4f to %.4f, kappa-1 = %.1e"%(n,m/me,c,AA.min()/(2*pi**2),AA.max()/(2*pi**2),AA.mean()/np.mean(AA**.5)**2-1))
    T=np.array([6,12,20,25.]); g0=np.array([9.628,10.663,11.937,12.595]); an=63.8; b1,b0=np.polyfit(T,g0,1); al=b1*1e12*hb/kB; print("isotropic rate: %.2f/ps + %.4f/ps/K T, alpha %.2f"%(b0,b1,al))
    G=lambda TT:(lambda l:(b0+b1*TT+an*abs(np.cos(2*l["ph"]))**12)*1e12)
    def rho(TT,B=0.,rate=None):   # Ohm per layer
        g=rate or G(TT); sx=sxy=0.
        for l in S[0]:
            Gm=g(l); w=l["dl"]/a; vx,vy,v=l["gx"]*t*a/hb,l["gy"]*t*a/hb,l["v"]*t*a/hb; u=vx+1j*vy
            if B==0: q=u/Gm
            else:   # (G + d/dt) q = u along the orbit, periodic, dt = hbar dl/(e B v); spectral-free exact recursion
                dt=w*hb/(e*B*v); N=len(w); x=np.exp(-Gm*dt); src=u/Gm*(1-x); acc=0j
                for i in range(N): acc=acc*x[i]+src[i]
                acc/= -np.expm1(-np.sum(Gm*dt)); q=np.zeros(N,complex)
                for i in range(N): new=acc*x[i]+src[i]; q[i]=(acc+new)/2; acc=new
            f=e*e/(2*pi*pi*hb)*w/v; z=np.sum(f*np.conj(u)*q); sx+=z.real/2; sxy+=z.imag/2
        sx/=len(S[0]); sxy/=len(S[0]); return sx/(sx*sx+sxy*sxy)
    est=lambda r:n/(a*a)*e*e*r/m   # Drude estimate of a rate, 1/s
    r0=[rho(x) for x in T]; sl=np.polyfit(T,r0,1)[0]; r33=[rho(x,33.) for x in T]; s33=np.polyfit(T,r33,1)[0]
    print("rho at 6,12,20,25 K (muOhm cm): B=0 "+" ".join("%.1f"%(x*d*1e8) for x in r0)+" ; 33 T "+" ".join("%.1f"%(x*d*1e8) for x in r33)); print("slope per layer: %.2f Ohm/K at B=0, %.2f at 33 T; Drude estimate of alpha from the slope %.3f, alpha put in %.3f, ratio %.3f"%(sl,s33,est(sl)*hb/kB,al,al/(est(sl)*hb/kB))); assert abs(al/(est(sl)*hb/kB)-1.95)<.02 and abs(m/me-7.8)<.05
    for TT in(0,25,50,100): print("T=%3d: F %.3f, C/F %.3f ; total rate: estimate %.1f/ps, DOS average %.1f/ps"%(TT,F_of(S,G(TT)),c/F_of(S,G(TT)),est(rho(TT))/1e12,mean(S,lambda l:G(TT)(l)*l["dl"]/l["v"])/D/1e12))
    Ss=S; S=[[line(Band(-.1364,.0682),-.84,0.,4000)]]; l=S[0][0]; n=filling(S); D=np.sum(l["dl"]/l["v"]); m=hb*hb*D/(2*pi*a*a*t)
    print("== strong field (one line, mu=-.84): estimate at 3e5 T %.3f/ps, formula pi<k^2 G>/A %.3f/ps"%(est(rho(25,3e5))/1e12,pi*np.sum(l["r"]**2*G(25)(l)*l["dl"]/l["v"])/D/l["A"]/1e12))
    print("slope of it: %.4f/ps/K, formula %.4f ; rate put in %.4f"%((est(rho(25,3e5))-est(rho(5,3e5)))/2e13,pi*b1*np.sum(l["r"]**2*l["dl"]/l["v"])/D/l["A"],b1))
    print("== elastic part multiplied by c (2203.05035 describes three crystals by c = .43, 1, 1.72); alpha read from the slope between 20 and 70 K")
    S=Ss; n=filling(S); D=mean(S,lambda l:l["dl"]/l["v"]); m=hb*hb*D/(2*pi*a*a*t)
    for cc in(0.,.43,1.,1.72):
        Gc=lambda TT:(lambda l:(cc*(b0+an*abs(np.cos(2*l["ph"]))**12)+b1*TT)*1e12); q=est((rho(70,0,Gc(70))-rho(20,0,Gc(20)))/50)*hb/kB; print("c=%.2f: read %.3f of %.3f"%(cc,q,al))
    print("== Tl2201, Tc = 15 K, line and rate printed in 0708.2086 (Table I) and 0905.2504: k = k0 - k4 cos 4phi, one cyclotron frequency, rate (1 + alpha cos 4phi)")
    ph=(np.arange(4000)+.5)*2*pi/4000; h=2*pi/4000
    for k4,wt,alp in((.038,.27,.31),(.034,.28,.32)):
        k=.730-k4*np.cos(4*ph); dk=4*k4*np.sin(4*ph); v=np.hypot(k,dk); dl=v*h; A=np.sum(k*k)*h/2; C=np.sum(v*dl)*np.sum(dl/v)/(4*pi*A); w=v*dl/np.sum(v*dl); u=dl/v/np.sum(dl/v); G=1+alp*np.cos(4*ph); g=np.cos(2*ph)**2
        print("k4=%.3f: C %.4f; 40 K: estimate/DOS average of the total rate %.3f; T-linear part cos^2(2phi), isotropic residual rate, T to 0: read/DOS average %.3f"%(k4,C,1/(C*np.sum(w/G)*np.sum(u*G)),np.sum(w*g)/C/np.sum(u*g)))
    print("== published estimates computed again: alpha = (A/d) n e^2 hbar/(m* kB)")
    for nm,Ad,nn,ms,aa,pub in(("Nd-LSCO .24",7.4,.76,12,3.75,.7),("LSCO .26",8.2,.74,9.8,3.76,.9),("Bi2212 .23",8.0,.77,8.4,3.83,1.1),("Bi2201 .40",8.,.60,7.,3.8,1.0)):
        x=Ad*nn/(aa*1e-10)**2*e*e*hb/(ms*me*kB); print("%-12s %.2f, printed %.1f"%(nm,x,pub)); assert abs(x-pub)<.1
    print("== random tests of Theorem 1: smallest (DOS average of G)/(estimate)")
    rng=np.random.default_rng(1); ph=(np.arange(400)+.5)*2*pi/400; E=lambda s:np.exp(sum(rng.normal()*s/k*np.cos(k*ph+rng.uniform(0,2*pi)) for k in range(1,7))); w=9e9; single=0; N=6000
    for it in range(N):
        s=np.zeros((2,2)); A=D=g=0
        for j in range(rng.integers(1,4)):
            r=E(rng.choice([0,.02,.2])); x,y=r*np.cos(ph),r*np.sin(ph)*rng.uniform(.3,1); dx,dy=(np.roll(x,-1)-x),(np.roll(y,-1)-y); dl=np.hypot(dx,dy); v,G1=E(rng.choice([0,.1,.5])),E(rng.choice([0,.1,1.])); nx,ny=dy/dl,-dx/dl
            A+=abs(np.sum(x*np.roll(y,-1)-y*np.roll(x,-1)))/2; D+=np.sum(dl/v); g+=np.sum(G1*dl/v); s+=[[np.sum(nx*nx*v/G1*dl),np.sum(nx*ny*v/G1*dl)],[np.sum(nx*ny*v/G1*dl),np.sum(ny*ny*v/G1*dl)]]
        f=2*pi*A/D; w=min(w,g/D/(f/np.linalg.det(s)**.5)); single+=f*np.linalg.inv(s)[0,0]>g/D*(1+1e-9)
    print("%d random sets of 1 to 3 lines: smallest ratio %.5f ; control, one direction only: %d violations"%(N,w,single)); assert w>=1-1e-9 and single>0
    nt,npz=60,120; th=(np.arange(nt)+.5)*pi/nt; f=(np.arange(npz)+.5)*2*pi/npz; TH,FI=np.meshgrid(th,f,indexing="ij"); dir=lambda a,b:np.array([np.sin(a)*np.cos(b),np.sin(a)*np.sin(b),np.cos(a)]); w=9e9
    for it in range(600):
        Q=rng.normal(size=(3,3))*rng.choice([0,.03,.25]); qv=rng.normal(size=3)*rng.choice([0,.3]); lr=lambda u:np.einsum("iab,ij,jab->ab",u,Q,u)+np.einsum("i,iab->ab",qv,u)**3
        U=dir(TH,FI); r=np.exp(lr(U)); q=1e-5; rt=r*(lr(dir(TH+q,FI))-lr(dir(TH-q,FI)))/(2*q); rf=r*(lr(dir(TH,FI+q))-lr(dir(TH,FI-q)))/(2*q)
        et=np.array([np.cos(TH)*np.cos(FI),np.cos(TH)*np.sin(FI),-np.sin(TH)]); ef=np.array([-np.sin(FI),np.cos(FI),0*FI]); vec=(r*r*np.sin(TH)*U-r*np.sin(TH)*rt*et-r*rf*ef)*pi/nt*2*pi/npz; dS=np.sqrt((vec**2).sum(0)); nn=vec/dS; V=np.sum(r**3*np.sin(TH))/3*pi/nt*2*pi/npz
        X=lambda s:np.exp(s*np.einsum("iab,ij,jab->ab",U,rng.normal(size=(3,3)),U)); v,G1=X(rng.choice([0,.3])),X(rng.choice([0,.5])); D=np.sum(dS/v); s3=np.einsum("iab,jab,ab->ij",nn,nn,v/G1*dS); w=min(w,np.sum(G1*dS/v)/D/(4*pi*V*(3*V/4/pi)**(1/3)/D/np.linalg.det(s3)**(1/3)))
    print("600 random closed surfaces: smallest ratio %.5f"%w); assert w>1-1e-4
    r=np.array([1,1.3,2.]); print("open cylinders, circles of radius 1, 1.3, 2 with loop dl/v proportional to the radius, G = 1: estimate/G = %.5f = <A>/<sqrt A>^2 = %.5f"%(np.mean(r*r)/(np.mean(r*r/r)*np.mean(r)),np.mean(r*r)/np.mean(r)**2))
    print("== controls: a slope can lie above the T-linear rate"); G0=np.array([1,10.]); F=np.mean(1/G0**2)/np.mean(1/G0)**2; print("circle, one speed, residual rates 1 and 10 on equal parts, uniform T-linear rate: read/true = %.3f"%F); v=np.array([1,3.]); g=np.array([0,1.]); x=np.sum(v*g)/v.sum()/(v.mean()*(1/v).mean())/(np.sum(g/v)/np.sum(1/v)); print("circle, speeds 1 and 3, isotropic residual rate, T-linear rate on the fast half only: read/DOS average = %.3f"%x); assert F>1 and x>1
    print("ALL CHECKS PASSED ; peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
