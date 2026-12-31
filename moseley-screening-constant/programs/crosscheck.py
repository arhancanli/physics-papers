# second program for the finite-Z numbers of Section 6 (floating point). usage: crosscheck.py Z Z ...
# Lobatto finite elements. Hole states relaxed in Slater's local exchange potential; on these orbitals the Hartree-Fock energy (average of configuration).
# Relativistic shift of K-L3: Dirac minus Schroedinger, half a hole in 1s and in 2p, both self-consistent, point nucleus, no Breit, no QED.
import numpy as np, sys, time, resource
from numpy.polynomial import legendre as L
c0=137.035999; ORD=11
def lob(p):
    cp=np.zeros(p+1);cp[p]=1; x=np.concatenate([[-1],np.sort(L.legroots(L.legder(cp)).real),[1]]); w=2/(p*(p+1)*L.legval(x,cp)**2)
    Pv=L.legval(x,cp); Dm=np.zeros((p+1,p+1))
    for i in range(p+1):
        for j in range(p+1):
            if i!=j: Dm[i,j]=Pv[i]/(Pv[j]*(x[i]-x[j]))
    Dm[0,0]=-p*(p+1)/4;Dm[p,p]=p*(p+1)/4
    return x,w,Dm
class Grid:
    def __init__(s,Z,rmax=45.,q=1.7):
        e=[rmax]
        while e[-1]>.01/Z: e.append(e[-1]/q)
        e=[0.]+e[::-1]; x,w,Dm=lob(ORD); s.ne=len(e)-1; n=s.ne*ORD+1
        s.r=np.zeros(n);s.W=np.zeros(n);s.S=np.zeros((n,n));s.el=[]
        for k in range(s.ne):
            h=(e[k+1]-e[k])/2; ix=np.arange(k*ORD,(k+1)*ORD+1); s.r[ix]=e[k]+h*(x+1); s.W[ix]+=w*h
            s.S[np.ix_(ix,ix)]+=Dm.T@np.diag(w*h)@Dm/h**2; s.el.append((ix,w*h,Dm/h))
        s.i=np.arange(1,n-1); s.ri=s.r[1:-1]; s.Wi=s.W[1:-1]; s.sq=np.sqrt(s.Wi); s.n=n
        s.Si=s.S[np.ix_(s.i,s.i)]; s.T=s.Si/np.outer(s.sq,s.sq)/2
        s.inv=[np.linalg.inv(s.Si+np.diag(k*(k+1)*s.Wi/s.ri**2)) for k in range(7)]; s.bc=-s.S[1:-1,-1]; s.R=e[-1]
    def y(s,k,rho): # r*int r<^k/r>^{k+1} rho
        yR=np.sum(s.Wi*s.ri**k*rho)/s.R**k
        return s.inv[k]@((2*k+1)*s.Wi*rho/s.ri+s.bc*yR)
    def Gk(s,k,rho): return np.sum(s.Wi*rho*s.y(k,rho)/s.ri)
    def Fk(s,k,a,b): return np.sum(s.Wi*a*s.y(k,b)/s.ri)
    def nr(s,l,V):
        w,v=np.linalg.eigh(s.T+np.diag(l*(l+1)/2/s.ri**2+V)); return w,v/s.sq[:,None]
    def dirac(s,kap,V,E): # second-order form for the large component at given E; returns eigenvalues, G, F^2+G^2 maker
        n=s.n; M=np.zeros((n,n)); B=np.zeros(n); B[1:-1]=1/(1+(E-V)/(2*c0**2)); B[-1]=1/(1+E/(2*c0**2)); parts=[]
        for ix,wh,Dh in s.el:
            rr=s.r[ix]; A=Dh.copy(); g=np.where(rr>0,kap/np.where(rr>0,rr,1),0.); A[np.arange(len(ix)),np.arange(len(ix))]+=g
            b=B[ix].copy()
            if rr[0]==0: b[0]=0
            M[np.ix_(ix,ix)]+=.5*(A.T*(wh*b))@A; parts.append((ix,A,b,wh))
        H=M[1:-1,1:-1]/np.outer(s.sq,s.sq)+np.diag(V); w,v=np.linalg.eigh(H); return w,v/s.sq[:,None],parts
def tj(a,k,b): # (a k b;000)^2
    from math import factorial as f
    J=a+b+k
    if J%2 or k<abs(a-b) or k>a+b: return 0.
    g=J//2; return f(J-2*a)*f(J-2*k)*f(J-2*b)/f(J+1)*(f(g)/(f(g-a)*f(g-k)*f(g-b)))**2
CORE="1s2 2s2 2p6 3s2 3p6"
CF={18:CORE,29:CORE+" 3d10 4s1",42:CORE+" 3d10 4s2 4p6 4d5 5s1",54:CORE+" 3d10 4s2 4p6 4d10 5s2 5p6",80:CORE+" 3d10 4s2 4p6 4d10 4f14 5s2 5p6 5d10 6s2"}
def conf(Z,h1,h2):
    o=[[int(t[0]),"spdf".index(t[1]),float(t[2:])] for t in CF[Z].split()]
    o[0][2]-=h1; o[2][2]-=h2; return o
def vx(g,rho,al): d=np.maximum(rho,0)/(4*np.pi*g.ri**2); return -1.5*al*(3*d/np.pi)**(1/3), -1.125*al*(3/np.pi)**(1/3)*np.sum(g.Wi*4*np.pi*g.ri**2*d**(4/3))
def scf(g,Z,o,al,rel=False,V=None):
    lmax=max(x[1] for x in o)
    if V is None: V=-Z/g.ri+(sum(x[2] for x in o)-1)/g.ri*(1-np.exp(-1.2*Z**(1/3)*g.ri))
    mem={}
    for it in range(120):
        P=[];eps=[];rho=0
        if not rel:
            sp=[g.nr(l,V) for l in range(lmax+1)]
            for n,l,q in o: w,v=sp[l]; p=v[:,n-l-1]; P.append(p);eps.append(w[n-l-1]); rho=rho+q*p*p
        else:
            for n,l,q in o:
                for kap in ([-1] if l==0 else [l,-l-1]):
                    E=mem.get((n,kap)) or -Z*Z/2/n**2*.3
                    for _ in range(8 if it<3 else 2):
                        w,v,parts=g.dirac(kap,V,E); En=w[n-l-1]; ok=abs(En-E)<1e-9*abs(En); E=En
                        if ok: break
                    mem[(n,kap)]=E; Gf=np.zeros(g.n); Gf[1:-1]=v[:,n-l-1]; F2=np.zeros(g.n); 
                    for ix,A,b,wh in parts: F2[ix]+=wh*(b*(A@Gf[ix])/(2*c0))**2
                    d=Gf[1:-1]**2+F2[1:-1]/g.Wi; d/=np.sum(g.Wi*d); rho=rho+q*(2*abs(kap))/(4*l+2)*d; eps.append(E)
        vh=g.y(0,rho)/g.ri; vv,ex=vx(g,rho,al); Vn=-Z/g.ri+vh+vv; dl=np.max(np.abs((Vn-V)*g.ri))/Z
        if dl<(1e-7 if not rel else 1e-6): break
        V=V+.4*(Vn-V)
    res=dict(V=V,eps=eps,it=it,mem=mem)
    if not rel:
        I=[np.sum(g.Wi*0)+p@(np.diag(g.Wi*(l*(l+1)/2/g.ri**2-Z/g.ri))+g.Si/2)@p for (n,l,q),p in zip(o,P)]
        e1=sum(x[2]*i for x,i in zip(o,I)); res['Exa']=e1+.5*np.sum(g.Wi*rho*vh)+ex
        E=e1
        for a,(n,l,q) in enumerate(o):
            r=P[a]**2; E+=q*(q-1)/2*(g.Fk(0,r,r)-(2*l+1)/(4*l+1)*sum(tj(l,k,l)*g.Fk(k,r,r) for k in range(2,2*l+1,2)))
            for b in range(a):
                m,lb,qb=o[b]; E+=q*qb*(g.Fk(0,r,P[b]**2)-.5*sum(tj(l,k,lb)*g.Gk(k,P[a]*P[b]) for k in range(abs(l-lb),l+lb+1,2)))
        res['Ehf']=E; T=sum(x[2]*(p@(np.diag(g.Wi*l*(l+1)/2/g.ri**2)+g.Si/2)@p) for x,p,l in zip(o,P,[x[1] for x in o])); res['vir']=-(res['Exa']-T)/T
    return res
sof=lambda Z,w: Z-np.sqrt(w/.375)
if __name__=="__main__":
    g=Grid(54); E=-54**2/2
    for _ in range(12): w,v,_p=g.dirac(-1,-54/g.ri,E); E=w[0]
    print("control, hydrogen-like ion Z = 54: Dirac 1s error %.1e, Schroedinger 2p error %.1e hartree"%(E-c0**2*(np.sqrt(1-(54/c0)**2)-1),g.nr(1,-54/g.ri)[0][0]+54**2/8))
    for Z in map(int,sys.argv[1:]):
        g=Grid(Z); best=[]
        for h in ((1,0),(0,1)):                       # hole in 1s, hole in 2p; the strength al of the local exchange is chosen by the lowest energy
            V=None; r=[]
            for al in (.67,.74,.82): R=scf(g,Z,conf(Z,*h),al,V=V); V=R['V']; r.append(R['Ehf'])
            best.append(r)
        om=min(best[0])-min(best[1]); al3=[sof(Z,x-y) for x,y in zip(*best)]
        o=conf(Z,.5,.5); a=scf(g,Z,o,2/3); b=scf(g,Z,o,2/3,rel=True,V=a['V'])
        sh=b['mem'][(2,-2)]-b['mem'][(1,-1)]-a['eps'][2]+a['eps'][0]
        print(f"Z {Z} omega {om:.4f} hartree s {sof(Z,om):.4f} (for the three al: {min(al3):.4f} to {max(al3):.4f}) shift KL3 {sh:.4f} hartree",flush=True)
    print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
