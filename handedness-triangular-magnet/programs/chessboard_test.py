# tests for Section 7: usage: python3 chessboard_test.py, numpy; last line must be RESULT ok
# (a) strip chessboard with exact transfer matrices (clock spins, 6 states); (b) reflections halve the density of unlike neighbours; (c) P(bad) in a Monte Carlo run
import numpy as np, itertools
rng=np.random.default_rng(5); q=6; W=4
st=np.array(list(itertools.product(range(q),repeat=W))); n=len(st)
E=np.array([[[.25*abs(np.exp(2j*np.pi*a/q)+np.exp(2j*np.pi*b_/q)+np.exp(2j*np.pi*c/q))**2 for c in range(q)] for b_ in range(q)] for a in range(q)])
def T(lab,b,mir):      # strip between row r (bottom) and r+1: triangles t-_x={x,x+1;x'} , t+_x={x+1;x'+1,x'}; lab[x,k]; mir: same strip reflected (bottom and top exchanged)
    f=[np.exp(-b*E),np.full((q,)*3,np.exp(-b/4))]; M=np.ones((n,n))
    lo,hi=st[:,None,:],st[None,:,:]
    for x in range(W):
        y=(x+1)%W; M=M*f[lab[x,0]][lo[...,x],lo[...,y],hi[...,x]]*f[lab[x,1]][lo[...,y],hi[...,y],hi[...,x]]
    return M/q**W
worst=-9
for b in(1.,4.):
    for trial in range(6):
        labs=rng.integers(0,2,(4,W,2)); 
        # rows 0..3 with rectangular identification: strips 1,3 are drawn in mirrored form (transposed matrices), as after reflections
        Ms=[T(labs[r],b,0) for r in range(4)]; tr=lambda a,b_,c,d: np.trace(a@b_.T@c@d.T)
        z=tr(*Ms); each=[tr(m,m,m,m) for m in Ms]; worst=max(worst,np.log(z)-sum(np.log(each))/4)
print("strip chessboard: max of ln Z - mean ln Z_r",worst)
# (b) pattern: lab[x1,x2,k] on P-periodic lattice; strips along e1 (x2 fixed); reflection y->-y maps x=(a,b)->(a+b,-b), t- <-> t+
def nb(p,u):   # triangle (a,b,k), neighbours across edges of direction e1,e2,e3
    a,b,k=u; return [(a,b-1,1),(a-1,b,1),(a,b,1)] if k==0 else [(a,b+1,0),(a+1,b,0),(a,b,0)]
N=48
def dens(L): 
    D=np.zeros(3); t=0
    for a in range(N):
        for b in range(N):
            for d,(c,e,k) in enumerate(nb(None,(a,b,0))): D[d]+=L[a,b,0]!=L[c%N,e%N,k]
    return D/N**2,L.sum()/N**2
def refl1(L,r):  # keep strip x2=r (r even assumed for origin), reflect over and over in lines x2 = integers
    M=np.zeros_like(L)
    for b in range(N):
        j=b-r
        for a in range(N):
            for k in(0,1):
                # position of triangle centroid in cartesian coordinates
                X=a+b/2+(.5 if k==0 else 1.); 
                if j%2==0: a0=a+(j//2); M[a,b,k]=L[a0%N,r,k]       # translation by j*(e2-e1/2)
                else:      # mirror image: triangle t- (base below) <-> t+ (base above) with the same X
                    k0=1-k; a0=X-r/2-(.5 if k0==0 else 1.); assert abs(a0-round(a0))<1e-9; M[a,b,k]=L[int(round(a0))%N,r,k0]
    return M
L=rng.integers(0,2,(N//2,N//2,2)); L[:10,:10]=1; L=np.tile(L,(2,2,1));   # period N/2: the reflected pattern has twice the period
D0,d0=dens(L); av=np.zeros(3); m=0
for r in range(N): D,d=dens(refl1(L,r)); av+=D/N; m+=d/N
print("unlike densities before",D0,"density of ones",d0); print("after averaging over strips",av,"expected (0,x,x), x =",(D0[1]+D0[2])/2,"density of ones",m)
ok=worst<1e-9 and abs(av[0])<1e-12 and abs(av[1]-(D0[1]+D0[2])/2)<1e-12 and abs(av[2]-av[1])<1e-12 and abs(m-d0)<1e-12
# (c) heat bath Monte Carlo, planar spins on 24x24 torus
Ls=24
for b in(14.,20.):
    x1,x2=np.meshgrid(np.arange(Ls),np.arange(Ls),indexing="ij"); u=np.exp(2j*np.pi*((x1-x2)%3)/3); cnt=[];ch=[]
    for sw in range(3000):
        for c in range(3):
            h=sum(np.roll(u,s,(0,1)) for s in((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1))); k=b*abs(h); a=rng.vonmises(np.angle(-h),k); mk=(x1-x2)%3==c; u=np.where(mk,np.exp(1j*a),u)
        if sw>300: 
            A,B,C=u,np.roll(u,-1,0),np.roll(u,-1,1); e=.25*abs(A+B+C)**2; cnt.append((e>=.25).mean()); ch.append(((A.conj()*B).imag+(B.conj()*C).imag+(C.conj()*A).imag).mean()*2/3**1.5)
    dl=np.exp(-b/4)*(np.pi*np.sqrt(b)*np.exp(.5))**.5; print("b",b,"P(bad) simulated %.2e"%np.mean(cnt),"proved bound %.3f"%dl,"chirality %.3f"%np.mean(ch)); ok&=np.mean(cnt)<dl
print("RESULT","ok" if ok else "FAIL")
