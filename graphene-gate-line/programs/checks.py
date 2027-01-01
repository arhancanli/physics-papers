# Checks with programs of another kind (none of the other files is used except the strip with random potentials, for the tilted line):
# (A) honeycomb lattice with its TRUE bond length .142 nm, infinitely wide strip, contacts along zigzag rows and along armchair rows, recursive Green functions;
# (D) the computed device of device.py: its density from the lattice, its potential from finite differences, its conductance from the lattice;
# (B) real zigzag side edges: lattice with the bond length enlarged 12 times; (C) line tilted against the contacts (layers as in puddles.py, no puddles).
# Slices j with matrix H_j, hopping h to the next slice. Leads: doped graphene, doubling of the cell until nothing changes. Units meV, nm.
import numpy as np, sys, resource
hv=658.212; kB=.0861733; L=200.; bad=0
def gl(a,b,n): x,w=np.polynomial.legendre.leggauss(n); return (a+b)/2+(b-a)/2*x,(b-a)/2*w
def nodes(T,n): x,w=np.polynomial.legendre.leggauss(n); return 2*kB*T*np.arctanh(x),w/2
H_=lambda a:np.conj(np.swapaxes(a,-1,-2)); inv=np.linalg.inv
def surface(es,e,a,z):               # surface Green function of a half infinite lead: matrix es of the outer cell, e of all others, a = <cell behind|H|outer cell>
    I=np.eye(e.shape[-1]); b=np.swapaxes(a,-1,-2).copy() if np.ndim(a)==2 else H_(a)
    for i in range(60):
        g=inv(z*I-e); ag=a@g; bg=b@g; es=es+bg@a; e=e+ag@b+bg@a; a,b=ag@a,bg@b
        if max(abs(a).max(),abs(b).max())<1e-9: return inv(z*I-es)
    raise SystemExit('FAIL: lead not converged')
def transmission(Hs,h,V,SL,SR,E):  # Hs: list of slice matrices (used cyclically); h = <j+1|H|j>; SL, SR self energies of the leads
    n=Hs[0].shape[-1]; I=np.eye(n); N=len(V); S=SL; F=None; hd=H_(h); G=lambda s:1j*(s-H_(s))
    for j in range(N):
        M=(E-V[j])*I-Hs[j%len(Hs)]-S
        if j==N-1: M=M-SR
        g=inv(M); F=g if F is None else F@hd@g; S=h@g@hd
    return np.einsum('...ij,...jk,...kl,...il->...',G(SL),F,G(SR),F.conj()).real if n<9 else np.sum((G(SL)@F@G(SR))*F.conj()).real
def profile(N,dx,V0,d=20.): x=(np.arange(N)+.5)*dx; c=N*dx/2; return V0*np.clip((np.minimum(x+dx/2,c+d/2)-np.maximum(x-dx/2,c-d/2))/dx,0,1)
def wide(kind,V0,T,UL=-300.,acc=.142,vfac=1.,nk=40,ne=8): # conductivity of an infinitely wide strip, e^2/h
    t=hv/(1.5*acc)*vfac; a=3**.5*acc; E,w=nodes(T,ne); K,kw=[np.concatenate(z) for z in zip(gl(0,.04,nk),gl(.04,.14,nk//2))]; tot=0
    for sg in (1,-1):
        z=np.zeros((len(K),2,2),complex); h=z.copy(); H0=z.copy()
        if kind=='zigzag': t1=2*t*np.cos((2*np.pi/3/a+sg*K)*a/2); H0[:,0,1]=H0[:,1,0]=t1; h[:,0,1]=t; dx=1.5*acc; val=2
        else: p=t*np.exp(1.5j*acc*sg*K); H0[:,0,1]=p; H0[:,1,0]=p.conj(); h[:,0,1]=h[:,1,0]=t; dx=a/2; val=1
        N=round(L/dx); V=V0((np.arange(N)+.5)*L/N) if callable(V0) else profile(N,dx,V0); hd=H_(h); LE=H0+UL*np.eye(2)
        for e,we in zip(E,w):
            gl_=surface(LE,LE,hd,e+1e-3j); gr_=surface(LE,LE,h,e+1e-3j); tr=transmission([H0],h,V,h@gl_@hd,hd@gr_@h,e); tot+=we*(kw@tr)*val
    return 2*N*dx/(2*np.pi)*tot
def ribbon(V0s,T,W,scale,UL=-100.,mus=(0.,),ne=4): # zigzag side edges; slices of half a period, each chain has one atom in each slice; returns conductivity. Never a node at E = 0, where edge states make it singular
    acc=.142*scale; t=hv/(1.5*acc); dx=3**.5*acc/2; nc=2*round(W/(3*acc)); W=nc*1.5*acc; N=2*round(L/dx/2); z=lambda:np.zeros((nc,nc),complex); H=[z(),z()]
    for j in (0,1):
        for m in range(nc-1):
            if (m+j)%2: H[j][m,m+1]=H[j][m+1,m]=t
    I=np.eye(nc); h=t*I; out=np.zeros((len(V0s),len(mus))); E,w=nodes(T,ne)
    def lead(p,z): g=t*t*inv((z-UL)*I-H[1-p]); return surface(H[p]+UL*I+g,H[p]+UL*I+2*g,g,z)  # outer slice of kind p; the slices of the other kind are eliminated
    for im,mu in enumerate(mus):
        for e,we in zip(E+mu,w):
            gL=lead(1,e+1e-3j); gR=lead(0,e+1e-3j)
            for iv,V0 in enumerate(V0s): out[iv,im]+=we*transmission(H,h,profile(N,dx,V0),t*t*gL,t*t*gR,e)*2*N*dx/W
    return out,W
def density(U,x,Uc,om,wo,T,nuni):  # density of the open strip at given potential, from the lattice (contacts along zigzag rows), minus the lattice sheet with the local potential
    acc=.142; t=hv/(1.5*acc); a=3**.5*acc; dx=1.5*acc; N=round(L/dx); xc=(np.arange(N)+.5)*L/N; V=U(xc); n=np.zeros(N)
    K,kw=[np.concatenate(z) for z in zip(gl(0,.02,10),gl(.02,.1,12),gl(.1,.4,8),gl(.4,1.2,8))]
    for sg in (1,-1):
        t1=2*t*np.cos((2*np.pi/3/a+sg*K)*a/2)[:,None]; z=1j*om[None,:]; e=z-Uc; b=e*e-t1*t1+t*t; r=np.sqrt(b*b-4*e*e*t*t); g=(b-r)/(2*e*t*t); g=np.where(g.imag<0,g,(b+r)/(2*e*t*t))
        right=[None]*(N+1); right[N]=t*t*g
        for j in range(N-1,0,-1): q=1/(z-V[j]-right[j+1]); right[j]=t*t/(z-V[j]-t1*t1*q)
        S=t*t*g
        for j in range(N):
            zj=z-V[j]; SR=right[j+1]; A=1/(zj-S-t1*t1/(zj-SR)); B=1/(zj-SR-t1*t1/(zj-S)); u=zj*zj-t1*t1-t*t; w=np.sqrt(u*u-4*t1*t1*t*t); G0=2*zj/w; G0=np.where(G0.imag<0,G0,-G0)
            n[j]+=4/(2*np.pi)/np.pi/dx*(kw@(A+B-G0).real@wo); S=t*t/(zj-t1*t1/(zj-S))
    n+=nuni(V,T); return np.array([n[abs(xc-y)<1].mean() for y in x])
def electrostatics(n,Ul,Ub,Uc,h=10.,D=20.,w=20.,kap=4.9,e2=18095.1,s=2.): # finite differences: density n on the strip, conductors at fixed potential
    import scipy.sparse as sp; from scipy.sparse.linalg import splu
    X=np.arange(-301,L+302,s); Z=np.arange(-D,161,s); nx,nz=len(X),len(Z); F=np.full((nz,nx),np.nan); F[0]=Ub; F[-1]=Ub; F[:,0]=Ub; F[:,-1]=Ub
    g=round(D/s); F[g,((X<0)&(X>-200))|((X>L)&(X<L+200))]=Uc; F[round((D+h)/s),abs(X-L/2)<w/2]=Ul; q=np.zeros((nz,nx)); i0=int(np.argmin(abs(X-1))); q[g,i0:i0+len(n)]=e2/kap*n*s
    lap=lambda m:sp.diags([np.ones(m-1),-2*np.ones(m),np.ones(m-1)],[-1,0,1]); A=(sp.kron(sp.eye(nz),lap(nx))+sp.kron(lap(nz),sp.eye(nx))).tocsr(); f=F.ravel(); fix=~np.isnan(f); fr=np.where(~fix)[0]; fi=np.where(fix)[0]
    u=f.copy(); u[fr]=splu(A[fr][:,fr].tocsc()).solve(-q.ravel()[fr]-A[fr][:,fi]@f[fi]); return u.reshape(nz,nx)[g,i0:i0+len(n)]
def test(name,ok):
    global bad; bad+=not ok; print('%s: %s'%(name,'ok' if ok else 'FAIL'),flush=True)
def control(name,accepted): global bad; bad+=bool(accepted); print('CONTROL %s: %s'%(name,'ACCEPTED' if accepted else 'refused'),flush=True)
if __name__=='__main__':
    part=sys.argv[1] if len(sys.argv)>1 else 'ABDC'
    if 'A' in part:
        r={}
        for k in ('zigzag','armchair'):
            r[k]=[wide(k,0.,T) for T in (1,4)]+[wide(k,60.1,T) for T in (1,4,10)]; print('honeycomb lattice, true spacing, contacts along %s rows, doped by 300 meV: no line %.3f %.3f at 1, 4 K; line 20 nm, 60.1 meV: %.3f %.3f %.3f at 1, 4, 10 K'%(k,*r[k]),flush=True)
        test('lattice against the continuum (4.86 at 4 K, strip without line 1.28)',all(abs(v[3]-4.86)<.05 and abs(v[1]-1.28)<.01 for v in r.values()))
        c=wide('zigzag',60.1,4,vfac=1.5); print('wrong velocity (factor 1.5): %.3f'%c); control('a lattice with a wrong velocity gives the same conductance',abs(c-r['zigzag'][3])<.5)
    if 'B' in part:
        for W in (600.,1000.):
            o,w_=ribbon((0.,60.1),4,W,12,mus=(0.,-6.,6.)); print('zigzag side edges, width %.0f nm, bond length times 12: conductivity without line %.2f, with line %.2f, doped by -6 and 6 meV with line %.2f %.2f'%(w_,o[0,0],*o[1]),flush=True)
        test('zigzag side edges, 1000 nm: peak against doping',o[1,0]>1.3*max(o[1,1:]))
    if 'C' in part:
        import puddles as P
        y=np.minimum(P.y,2*P.W-P.y); s=[]
        for deg in (0,1,3,5,10):
            f=np.deg2rad(deg); c=L/2+np.tan(f)*(y-P.W/2); d=20/np.cos(f); x=P.x[:,None]; V=60.1*np.clip((np.minimum(x+2,c+d/2)-np.maximum(x-2,c-d/2))/4,0,1); s.append(P.sig(V,0))
        print('tilted line, width 1000 nm, 0 1 3 5 10 degrees, 4 K: '+' '.join('%.2f'%v for v in s)); test('tilt of 3 degrees costs less than 15 per cent',s[2]>.85*s[0]); control('a tilt of 10 degrees costs less than 15 per cent',s[4]>.85*s[0])
    if 'D' in part:
        import device as Q
        d=Q.Dev(Uc=-100.,D=20.,h=10.); out=[]
        for Ul,Ub in ((80.,8.),(0.,20.),(80.,-24.),(80.,32.)):
            U,n,e,_=d.solve(Ul,Ub); step=lambda U:(lambda y:U[np.clip((y/d.dx).astype(int),0,d.N-1)]); G1=5*d.sigma(U)[0]; G2=5*wide('zigzag',step(U),4,UL=-100.); u=U.copy()
            for it in range(6):    # second route to the whole solution: density from the lattice, potential from finite differences (device.py only proposes the steps)
                f=electrostatics(density(step(u),d.x,-100.,d.om,d.wo,4.,Q.nuni),Ul,Ub,-100.)-u; f=np.linalg.solve(np.eye(d.N)+d.K@(d.chi+np.diag(2*abs(u)/(np.pi*hv*hv))),f); u=u+f
                if abs(f).max()<.1: break
            G3=5*wide('zigzag',step(u),4,UL=-100.); c=(d.x>10)&(d.x<L-10)
            print('device, line %.0f, back gate %.0f mV: conductance %.2f; lattice in the same potential %.2f; everything by the second route %.2f (last step %.2f meV, potential differs by at most %.1f meV, in the middle by %.1f)'%(Ul,Ub,G1,G2,G3,abs(f).max(),abs(u-U)[c].max(),(u-U)[d.N//2]),flush=True); out.append((G1,G2,G3))
        o=np.array(out); test('conductance in the same potential within 1 per cent',(abs(o[:,1]/o[:,0]-1)<.01).all()); test('second route: a peak',o[0,2]>1.3*max(o[2,2],o[3,2]) and o[0,2]>1.3*o[1,2]); test('second route within 15 per cent',(abs(o[:,2]/o[:,0]-1)<.15).all())
        U,n,e,_=d.solve(80.,8.); u=electrostatics(0*n,80.,8.,-100.); control('the potential without the charge of the graphene is the same within 3 meV',abs(u-U)[(d.x>6)&(d.x<L-6)].max()<3)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20/(1 if sys.platform=='darwin' else 1/1024))); print('RESULT ok' if not bad else 'RESULT FAILED')
