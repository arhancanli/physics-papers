# Drag with trigonal warping (not isotropic): two-band Bernal layers, f = A(kx+i ky)^2 + v3 (kx-i ky), E = sqrt(D^2+|f|^2), tau independent of k. Stratified random sampling of k, cells in w, independent samples for the two layers.
# A layer pair (n1 > 0 > n2) has the electron-hole sign if D(n1,|n2|) > 0. Units eV, nm. Floating point.
import numpy as np, resource, sys
PK=1e6 if sys.platform=='darwin' else 1e3
rng=np.random.default_rng(3); kB=8.617e-5; A0=.0381/.033; ns=np.array([.02,.05,.2,.8])*1e-2
NR,NA,NWc=500,256,40; ok=True
def bands(x,y,D,v3,r):
    z=x+1j*y; g=A0*z*z+v3*z.conj(); E=np.sqrt(D*D+abs(g)**2); gx,gy=2*A0*z+v3,2j*A0*z-1j*v3; c=np.conj(g)
    Ev=np.sqrt(D*D+abs(g)**2/r**2); return E,(c*gx).real/E,(c*gy).real/E,Ev,(c*gx).real/Ev/r**2,(c*gy).real/Ev/r**2,(g.real/E,g.imag/E,D/E)
def sample(R,na=NA,nr=NR): t=(np.arange(nr)[:,None]+rng.random((nr,na)))/nr; a=2*np.pi*(np.arange(na)+rng.random((nr,na)))/na; k=R*t**1.5; return (k*np.cos(a)).ravel(),(k*np.sin(a)).ravel(),(k*1.5*R*t**.5*2*np.pi/nr/na).ravel()
def layer(T,D,v3,r,signs):
    kT=kB*T; KM=np.sqrt((15*kT+.03)*max(r,1)/A0); x,y,W=sample(KM,256,800); E,_,_,Ev,_,_,_=bands(x,y,D,v3,r); F=lambda e:1/(np.exp(np.minimum(e/kT,500))+1)
    N=lambda m:4*(W*(F(E-m)-F(Ev+m))).sum()/(2*np.pi)**2; mus=[]; Pi=[]
    for n in (s*n for s in signs for n in ns):
        a,b=-.4,.4
        for _ in range(45): m=(a+b)/2; a,b=(m,b) if N(m)<n else (a,m)
        mus.append(m); Pi.append((N(m+1e-4)-N(m-1e-4))/2e-4)
    WM=12*kT; out=np.zeros((len(mus),len(qs),len(an),NWc,2))
    for i,q in enumerate(qs):
        for j,th in enumerate(an):
            for val in (1,-1):                      # second valley: Gamma_K'(q) = -Gamma_K(-q)
                qx,qy=val*q*np.cos(th),val*q*np.sin(th); x,y,W=sample(KM+q); b1,b2=bands(x,y,D,v3,r),bands(x+qx,y+qy,D,v3,r); cut=np.minimum(np.hypot(x,y),np.hypot(x+qx,y+qy))<KM
                dot=sum(p*s for p,s in zip(b1[6],b2[6]))
                for s in (1,-1):
                    e=b1[0] if s>0 else -b1[3]; v=b1[1:3] if s>0 else (-b1[4],-b1[5])
                    for z in (1,-1):
                        Z=b2[0] if z>0 else -b2[3]; V=b2[1:3] if z>0 else (-b2[4],-b2[5]); w=Z-e; m=np.flatnonzero((w>0)&(w<WM)&cut); c=(w[m]/WM*NWc).astype(int); g=W[m]*(1+s*z*dot[m])/2; h=w[m]/2/kT
                        for l,mu in enumerate(mus):
                            p=g/(np.cosh(h)+np.cosh(np.clip((e[m]-mu)/kT+h,-300,300)))      # [f(e)-f(e+w)]/sinh(w/2T)
                            for d in (0,1): out[l,i,j,:,d]+=val*np.bincount(c,p*(V[d][m]-v[d][m]),NWc)
    return out,np.array(Pi)
qs=(np.arange(12)+.5)*.05; an=(np.arange(4)+.5)*np.pi/24
def drag(a,b):
    (G,P1),(H,P2)=a,b; v=2*np.pi*1.44/4/qs; e=np.exp(-4*qs); U=v*e/((1+v*P1[:,None,None])*(1+v*P2[None,:,None])-v*v*P1[:,None,None]*P2[None,:,None]*e*e)
    return np.einsum('aijwd,bijwd,abi,i->ab',G,H,U*U,qs)
def nd(a,b): return drag(a[0],b[1])/np.sqrt(np.outer(np.diag(drag(a[0],a[1])),np.diag(drag(b[0],b[1]))))   # a=(run,independent run)
two=lambda *x:(layer(*x),layer(*x))
for T in (70,215):
    a=two(T,.005,0.,1.,[1]); M=nd(a,a); print(f"{T} K isotropic: smallest D/sqrt(D D) {M.min():+.2f}",flush=True); ok&=M.min()>0
    L={(D,v):two(T,D,v,1.,[1]) for D in(.001,.005) for v in(.067,.1)}
    for k1,k2 in (((.005,.067),(.005,.067)),((.001,.067),(.005,.067)),((.001,.067),(.001,.067)),((.001,.1),(.005,.1)),((.001,.1),(.001,.1))):
        M=nd(L[k1],L[k2]); ok&=M.min()>0; print(f"{T} K half gaps {k1[0]*1e3:.0f},{k2[0]*1e3:.0f} meV, v3 {k1[1]} eV nm: rows n1 .02 .05 .2 .8:"," | ".join(" ".join(f"{x:+.2f}" for x in r) for r in M),flush=True)
err=[]
for r,w in ((1.0,0),(1.2,0),(1.6,1)):
    R=two(120,.005,0.,r,[1,-1]); e,h=[(G[:4],q[:4]) for G,q in R],[(G[4:],q[4:]) for G,q in R]; x=-np.diag(nd(e,h)); err.append(abs(x-1).max()) if r==1 else None; ok&=(x[1]<0)==bool(w); print(f"{'CONTROL ' if w else ''}120 K isotropic, mass ratio {r}: n1=-n2=.02 .05 .2 .8, + = electron-hole sign:"," ".join(f"{t:+.2f}" for t in x),"(Table: reversal below .038 for 1.3, .069 for 1.6)",flush=True)
print(f'noise: largest distance from the exact value 1 at mass ratio 1: {err[0]:.3f}'); ok&=err[0]<.1
print('ok' if ok else 'FAILED',f"peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/PK:.0f} MB")
sys.exit(0 if ok else 1)
