# Three-dimensional tests of the field of a dressed pair (floating point). L^3 torus, field F^b of two unit charges at the ends of bond b with uniform background,
# and the corrected field f^b = F^b + s^b. Written from the definitions; own flux count.
import numpy as np, itertools, sys
def green(L):
    k=2-2*np.cos(2*np.pi*np.arange(L)/L); D=k[:,None,None]+k[None,:,None]+k[None,None,:]; D[0,0,0]=1; g=1/D; g[0,0,0]=0
    return np.real(np.fft.ifftn(g))
def wrap(a,L): a=a%L; return a-L if a>L//2 else a                     # representative in (-L/2,L/2]
def field(G,x,i,corr):
    L=G.shape[0]; e=np.eye(3,dtype=int); y=(np.array(x)+e[i])%L; p=np.roll(G,x,(0,1,2))+np.roll(G,tuple(y),(0,1,2))
    F=np.stack([p-np.roll(p,-1,j) for j in range(3)])                 # E on (v,v+e_j) = p(v)-p(v+e_j), div = charges - 2/V
    if corr: r=np.array([wrap(a,L) for a in x]); s=-(2*r+e[i]-e[1])/L**3; F=F+s[:,None,None,None]
    return F
def flux(F): return np.array([F[j].take(0,axis=j).sum() for j in range(3)])        # through the plane between 0 and 1 of direction j
bad=0
for L in (3,4,5):
    G=green(L); bonds=[(x,i) for x in itertools.product(range(L),repeat=3) for i in range(3)]; ref=flux(field(G,(0,0,0),1,True)); rng=np.random.default_rng(L)
    # u=(-1)^n with n integer, closed on faces: winding w plus lattice gradient
    h=rng.integers(-3,4,(L,L,L)); w=np.array([1,0,1]); n=np.stack([np.roll(h,-1,j)-h for j in range(3)])
    for j in range(3): sl=[slice(None)]*3; sl[j]=L-1; n[j][tuple(sl)]+=w[j]
    res={}
    for corr in (True,False):
        m=0; ph=[]
        for x,i in bonds:
            F=field(G,x,i,corr); d=flux(F)-ref; m=max(m,np.abs(d-np.round(d)).max()); ph.append(np.exp(1j*np.pi*((n*F).sum()+n[i][x])))
        res[corr]=(m,np.abs(np.array(ph)-ph[0]).max())
    dv=max(abs(sum(field(G,x,i,True)[j]-np.roll(field(G,x,i,True)[j],1,j) for j in range(3)).sum()) for x,i in bonds[:5])
    print(f'L={L}: {len(bonds)} bonds, distance of the flux from a common leaf: corrected {res[True][0]:.1e}, CONTROL plain {res[False][0]:.3f}; phase of B_b in a trapped-flux copy, spread: corrected {res[True][1]:.1e}, CONTROL plain {res[False][1]:.2f}')
    bad+=res[True][0]>1e-9 or res[True][1]>1e-9 or res[False][0]<.1 or res[False][1]<.1
# harmonic estimate for the couplings of the theorem: every bond an oscillator, H = g^2 E^2/2 + J a^2/2, variance of E = omega/(2 g^2)
g2=25/9; om=50.; var=om/(2*g2)
print('harmonic estimate (independent oscillators, NOT the theorem): variance of E per bond %.2f'%var)
last=None
for L in (4,8,16,32,48):
    G=green(L); r=np.array([(wrap(a,L),wrap(b,L)) for a in range(L) for b in range(L)]); N=len(r); g=2*G[0]+np.roll(G[0],1,0)+np.roll(G[0],-1,0)   # plane x_1=0, bonds along direction 2
    s0=ab=w=q=sing=0.; self_=2*G[0,0,0]+2*G[0,1,0]+4*(r**2).sum(1)/L**3
    for a in range(N):
        d=(r-r[a])%L; c=g[d[:,0],d[:,1]]+4*(r@r[a])/L**3; ab+=np.abs(c).sum(); q+=np.exp(-2*(self_+self_[a]-2*c)/(8*var)).sum()
    w=np.exp(-2*self_/(8*var)).mean(); rem=q/N**2-w*w
    print(f'L={L}: |F|^2={2*G[0,0,0]+2*G[0,1,0]:.5f} (limit .67759), lost part of one dressed pair {1-np.exp(-self_[0]/(4*var)):.4f}; L x mean|(f^a,f^b)|={L*ab/N**2:.3f}; L x |remainder of W|^2/w^2={L*rem/w/w:.4f}; CONTROL contact at one bond: {1/np.exp(-self_[0]/(2*var))-1:.4f} for every L')
    bad+=(2*G[0,0,0]+2*G[0,1,0]>.67765) or L*rem/w/w>.05
print('ALL AS EXPECTED' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
