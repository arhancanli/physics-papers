"""Program C: Theorem 1.1, window only, by a third method; model written separately with complex Pauli matrices, Dirac matrices rotated explicitly by +-theta/2,
whole Brillouin zone, no symmetry of the model used, no code shared with programs A and B.
Cover: the cell spanned by g1, g2 as two equilateral triangles, divided adaptively. In a triangle (centre k0, circumradius rho):
 1. cut-off |k0-Q|<=R; the Schur complement lies between P H P - W - E and P H P + W - E, W = 9 al^2/(R-3al-E0) on sites with a missing neighbour (Lemma 3.3). The eigenvalues are enclosed by a
    congruence: X approximate eigenvectors, |X*X-1|<=e1, |X*MX-diag w|<=e2 give |lam_i-w_i|<=(e2+e1|w_i|)/(1-e1). So H_k0 has exactly m energies in (-bm,bm), all inside (-am,am).
 2. reduced basis Y = the m eigenvectors of P H P, residual r = |(1-YY*)HY| in the infinite space; (1-YY*)H(1-YY*) has no spectrum in (-(bm-r),bm-r).
 3. at k0+x, |x|<=rho: energies up to e=(r+rho)^2/(bm-r-rho-B) from the m x m matrix A0+x.J, evaluated on N^2 small triangles with Lipschitz constant 1.
usage: cert_c.py row NAME | controls"""
import sys, time
import numpy as np
r3=3**.5; q=np.array([[0,-1.],[r3/2,.5],[-r3/2,.5]]); g1=q[1]-q[0]; g2=q[2]-q[0]
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex)
def phys(theta_deg,wAB=110.,hv=5944.,Kd=1.703):
    e=hv*2*Kd*np.sin(np.radians(theta_deg)/2); return e,wAB/e,np.radians(theta_deg)/2      # meV scale, alpha, half angle
def basis(k,R):
    """plane waves p=k-Q, |p|<=R; layer 0: Q in lattice, layer 1: Q in lattice - q_j ; ordered by angle then radius (own order)"""
    n=int(R/1.5)+3; r=np.arange(-n,n+1); L=[]
    c=np.linalg.solve(np.array([g1,g2]).T,k); c=np.round(c).astype(int)
    for l in (0,1):
        for a in r+c[0]:
            for b in r+c[1]:
                Q=a*g1+b*g2-l*q[0]; p=k-Q
                if p@p<=R*R: L.append((np.arctan2(p[1],p[0]),l,a,b,p[0],p[1]))
    L.sort(); return L
def ham(k,al,ka,half,R=6.5,L=None):
    k=np.asarray(k,float); L=L or basis(k,R); N=len(L); ix={(l,a,b):i for i,(_,l,a,b,_,_) in enumerate(L)}
    H=np.zeros((2*N,2*N),complex); deg=np.zeros(N,int)
    U=lambda t:np.diag([np.exp(-1j*t/2),np.exp(1j*t/2)])
    s=[[U(t)@m@U(t).conj().T for m in (sx,sy)] for t in (half,-half)]
    for i,(_,l,a,b,px,py) in enumerate(L):
        H[2*i:2*i+2,2*i:2*i+2]=px*s[l][0]+py*s[l][1]
        if l==0:
            for j,(da,db) in enumerate(((0,0),(-1,0),(0,-1))):      # Q2=Q1-q_j = a g1+b g2 - q0 - (q_j-q0)
                t=ix.get((1,a+da,b+db))
                if t is None: continue
                T=al*(ka*np.eye(2)+np.cos(2*np.pi*j/3)*sx+np.sin(2*np.pi*j/3)*sy); H[2*i:2*i+2,2*t:2*t+2]=T; H[2*t:2*t+2,2*i:2*i+2]=T.conj().T; deg[i]+=1; deg[t]+=1
    return H,L,deg
def mid4(k,al,ka,half,R=6.5):
    w=np.linalg.eigvalsh(ham(k,al,ka,half,R)[0]); n=len(w)//2; return w[n-2:n+2]

u = 2.0 ** -53
ROWS = {"105-70": (1.05, 0.7, 4.6, 36.0, 110.0, 5944.0), "105-80": (1.05, 0.8, 5.2, 22.2, 110.0, 5944.0), "108-70": (1.08, 0.7, 2.6, 40.2, 110.0, 5944.0), "108-80": (1.08, 0.8, 2.9, 26.3, 110.0, 5944.0),
        "110-70": (1.10, 0.7, 4.4, 42.8, 110.0, 5944.0), "110-80": (1.10, 0.8, 3.9, 28.9, 110.0, 5944.0), "105-82": (1.05, 79.7 / 97.5, 5.1, 17.1, 97.5, 5253.0)}
fro = lambda M: np.sqrt((abs(M) ** 2).sum())
def enc(M,X=None):
    w,X=np.linalg.eigh(M); n=len(w); fx,fm=fro(X),fro(M); g=8*(n+4)*u
    G=X.conj().T@X-np.eye(n); e1=fro(G)+g*fx*fx+1e-15*n; S=X.conj().T@(M@X)-np.diag(w); e2=fro(S)+2*g*fx*fx*fm+1e-13*n
    assert e1<1e-3; return w,X,(e2+e1*abs(w))/(1-e1)*(1+1e-9)
def centre(k0):
    H,L,deg=ham(k0,al,ka,half,R); N=len(L); bd=np.repeat(deg<3,2).astype(float); lo,_,el=enc(H-np.diag(W0*bd)); hi,_,eh=enc(H+np.diag(W0*bd)); lo=lo-el; hi=hi+eh   # lo_i-E<=s_i(E)<=hi_i-E
    # choose index window [i0,i1): curves whose zero lies in (-bm,bm)
    best=None
    for i0 in range(N-9,N-1):
        for i1 in range(N+1,N+10):
            bm=min(-hi[i0-1],lo[i1],E0); am=max(-lo[i0],hi[i1-1])
            if bm>0 and am<bm-.06 and (best is None or bm>best[0]): best=(bm,am,i0,i1)
    bm,am,i0,i1=best; w,Y=np.linalg.eigh(H); Y=Y[:,i0:i1]; Y=np.linalg.qr(Y)[0]; m=i1-i0; A0=Y.conj().T@H@Y; A0=(A0+A0.conj().T)/2
    r=np.sqrt(fro(H@Y-Y@A0)**2+(9*al*al)*((abs(Y)**2).sum(1)*bd).sum())+1e-10
    s=[np.zeros((2*N,2*N),complex) for _ in range(2)]
    for i,(_,l,*_r) in enumerate(L):
        t=half if l==0 else -half; U=np.diag([np.exp(-1j*t/2),np.exp(1j*t/2)])
        for c,p in enumerate((sx,sy)): s[c][2*i:2*i+2,2*i:2*i+2]=U@p@U.conj().T
    J=[Y.conj().T@x@Y for x in s]; J=[(x+x.conj().T)/2 for x in J]
    return bm,am,N-i0,A0,J,r         # N-i0 = number of kept curves below the middle (indices i0..N-1)
def subs(V,N):   # centres of the N^2 small triangles of the triangle with vertices V
    a,b,c=V; P=[]
    for i in range(N):
        for j in range(N-i):
            P.append(a+((i+1/3)*(b-a)+(j+1/3)*(c-a))/N)
            if i+j<N-1: P.append(a+((i+2/3)*(b-a)+(j+2/3)*(c-a))/N)
    return np.array(P)
def tile(V):
    k0=V.mean(0); rho=np.hypot(*(V-k0).T).max()*(1+1e-12); stats['centres']+=1; bm,am,nb,A0,J,r=centre(k0)
    if am+r>=bm-r: return False
    D=bm-r-rho-B
    if D<=.05: return False
    e=(r+rho)**2/D+1e-10
    w0=np.linalg.eigvalsh(A0); a0=max(-w0[nb-1],w0[nb]); b0=min([-w0[nb-2]] if nb>1 else [E0])if nb>1 else E0; b0=min(b0,w0[nb+1] if nb+1<len(w0) else E0)
    if a0+e>A or b0-e<B: return False
    for N in (2,8,32):
        X=subs(V,N)-k0; w=np.linalg.eigvalsh(A0[None]+X[:,0,None,None]*J[0]+X[:,1,None,None]*J[1]); d=rho/N*(1+1e-9)+e
        a=np.maximum(-w[:,nb-1],w[:,nb]).max()+d; b=E0
        if nb>1: b=min(b,(-w[:,nb-2]).min()-d)
        if nb+1<w.shape[1]: b=min(b,w[:,nb+1].min()-d)
        if a<=A and b>=B:
            stats['ma']=max(stats['ma'],a); stats['mb']=min(stats['mb'],b)
            if rng.random()<.03:   # raw energies at a random point of the triangle, larger cut-off, against the bounds of this triangle
                z=rng.dirichlet(np.ones(3))@V; f=mid4(z,al,ka,half,7.5); stats['raw']+=1; stats['bad']+=int(abs(f[1:3]).max()>a or min(-f[0],f[3])<b)
            return True
    return False


def refute(V):
    """a certified energy that contradicts the statement, at one of the points of a mesh near the triangle V"""
    P=np.array([V.mean(0)+.01*(i*g1+j*g2)/np.hypot(*g1) for i in range(-8,9) for j in range(-8,9)]); f=np.array([mid4(x,al,ka,half,5.2) for x in P]); x=P[np.argmax(np.maximum(abs(f[:,1:3]).max(1)-A,B-np.minimum(-f[:,0],f[:,3])))]
    H,L,deg=ham(x,al,ka,half,7.5); N=len(L); bd=np.repeat(deg<3,2).astype(float); w=9*al*al/(7.5-3*al-E0)*(1+1e-9); lo,_,el=enc(H-np.diag(w*bd)); hi,_,eh=enc(H+np.diag(w*bd)); lo=lo-el; hi=hi+eh
    for i in range(N-3,N+3):
        if i in (N-1,N) and (lo[i]>A or hi[i]<-A): return x,lo[i],hi[i],'energy of the pair outside [-A,A]'
        if i not in (N-1,N) and lo[i]>-B and hi[i]<B: return x,lo[i],hi[i],'another energy inside (-B,B)'
    return None

def prove(th,ratio,Am,Bm,wAB,hv,deepest):
    global ka,al,half,sc,A,B,R,E0,de,W0,rng,stats,hist
    ka=ratio; sc,al,half=phys(th,wAB,hv); A=Am/sc*(1-1e-12); B=Bm/sc*(1+1e-12); R=6.5; E0=1.05; rng=np.random.default_rng(1); de=R-3*al-E0-1e-9; W0=9*al*al/de*(1+1e-9)
    stats=dict(tiles=0,centres=0,ma=0.,mb=9.,raw=0,bad=0); hist={}; st=[(np.array([0*g1,g1,g2]),0),(np.array([g1,g2,g1+g2]),0)]; area=0.
    while st:
        V,d=st.pop()
        if d>=4 and tile(V): stats['tiles']+=1; area+=.25**d/2; continue
        if d>=deepest: return False,V,area
        a,b,c=V; x,y,z=(a+b)/2,(b+c)/2,(c+a)/2; st+=[(np.array(t),d+1) for t in ((a,x,z),(x,b,y),(z,y,c),(x,y,z))]
    return True,None,area

if __name__=='__main__':
    t0=time.time(); a=sys.argv[1:]
    if a[:1]==['row']:
        ok,V,area=prove(*ROWS[a[1]],11); good=ok and abs(area-1)<1e-12 and stats['bad']==0
        print('row %s: alpha %.7f, half angle %.7f, unit %.4f meV; %d triangles, %d centres, area %.12f; reached: pair within %.3f, others beyond %.3f meV; %d raw values, %d violations; %.0f s'%(a[1],al,half,sc,stats['tiles'],stats['centres'],area,stats['ma']*sc,stats['mb']*sc,stats['raw'],stats['bad'],time.time()-t0))
        print('RESULT C row',a[1],'window only','OK' if good else 'FAILED')
    elif a[:1]==['controls']:
        good=True
        for name,p in (('angle 1.5 degrees',(1.5,.8,5.2,22.2,110.,5944.)),('ratio 1',(1.05,1.,5.2,22.2,110.,5944.)),('w_AB 125 meV',(1.05,.8,5.2,22.2,125.,5944.)),('A below the true width',(1.05,.8,5.0,22.2,110.,5944.)),('B above the true gap',(1.05,.8,5.2,22.6,110.,5944.))):
            ok,V,area=prove(*p,8); x=None if ok else refute(V)
            print('control %s (A %.1f, B %.1f meV): %s'%(name,p[2],p[3],'ACCEPTED' if ok else 'refused; '+('no certified reason' if x is None else 'at k = (%.4f, %.4f) certified energy in [%.4f, %.4f] meV: %s'%(*x[0],x[1]*sc,x[2]*sc,x[3]))),flush=True); good&=x is not None
        print('RESULT C controls: all false statements refuted','OK' if good else 'FAILED')
    else: print(__doc__)
