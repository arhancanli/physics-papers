"""First program: potential, linear triangles. All tables of the paper. sigma = [[sx, a], [-a, sy]], J = -sigma grad u, unit currents.
Pads 1 left, 2 bottom, 3 right, 4 top (counterclockwise), each in the middle of its side. State J: current 1 to 3, potential u. State J': 2 to 4, u'."""
import numpy as np, resource, sys, time
from fractions import Fraction as Fr
import scipy.sparse as sp, scipy.sparse.linalg as sl
T0=time.time(); rng=np.random.default_rng(3)
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>280: print('STOP memory',m); sys.exit(1)
    return m
class Film:
    def __init__(s,nx,ny,Lx=1.,Ly=1.):
        s.nx,s.ny,s.Lx,s.Ly=nx,ny,Lx,Ly; q=np.arange((nx+1)*(ny+1)).reshape(nx+1,ny+1); s.q=q; s.N=q.size
        X,Y=np.meshgrid(np.linspace(0,Lx,nx+1),np.linspace(0,Ly,ny+1),indexing='ij'); s.X,s.Y=X.ravel(),Y.ravel()
        a,b,c,d=q[:-1,:-1].ravel(),q[1:,:-1].ravel(),q[1:,1:].ravel(),q[:-1,1:].ravel(); i,j=np.divmod(np.arange(nx*ny),ny); e=((i+j)%2==0)[:,None]
        s.t=np.r_[np.where(e,np.c_[a,b,c],np.c_[a,b,d]),np.where(e,np.c_[a,c,d],np.c_[b,c,d])]; s.cx=np.tile((i+.5)*Lx/nx,2); s.cy=np.tile((j+.5)*Ly/ny,2)
        x,y=s.X[s.t],s.Y[s.t]; s.A=Lx*Ly/(nx*ny)/2; s.gx=np.c_[y[:,1]-y[:,2],y[:,2]-y[:,0],y[:,0]-y[:,1]]/(2*s.A); s.gy=np.c_[x[:,2]-x[:,1],x[:,0]-x[:,2],x[:,1]-x[:,0]]/(2*s.A)
        s.rim=np.r_[q[:-1,0],q[-1,:-1],q[:0:-1,-1],q[0,:0:-1]]; s.n=len(s.rim)
    def pads(s,w): n=s.nx; h=int(round(w*n/2)); s.h=h; s.c=[3*n+n//2,n//2,n+n//2,2*n+n//2]; return [s.rim[np.arange(p-h,p+h+1)%s.n] for p in s.c]
    def patch(s,P,ell=None): k,l=P.shape; return P[(s.cx/s.Lx*k).astype(int),(s.cy/s.Ly*l).astype(int)]
    def solve(s,sx,sy,a,pads,src,loss=None,rc=None,turned=False,tie=False):
        """rc: contact resistance times length (pads joined to the rim points through it); loss: -h u; turned: also field reversed; tie: the sink is held at the bath (u = 0) and takes what is left of the current"""
        sx,sy,a=[np.broadcast_to(z,s.cx.shape) for z in (sx,sy,a)]; X,Y=s.gx,s.gy
        K=s.A*(sx[:,None,None]*X[:,:,None]*X[:,None]+sy[:,None,None]*Y[:,:,None]*Y[:,None]+a[:,None,None]*(X[:,:,None]*Y[:,None]-Y[:,:,None]*X[:,None]))
        if loss is not None: K=K+(loss*s.A/3)[:,None,None]*np.eye(3)
        R,C,V=[np.repeat(s.t,3,1).ravel()],[np.tile(s.t,3).ravel()],[K.ravel()]; m=np.arange(s.N+len(pads)); z=[s.N+k for k in range(len(pads))]
        for k,p in enumerate(pads):
            if rc is None: m[p]=z[k]
            else:
                g=np.full(len(p),1/(s.nx*rc)); g[[0,-1]]/=2; P=np.full(len(p),z[k]); R+=[p,P,p,P]; C+=[p,P,P,p]; V+=[g,g,-g,-g]
        u_,inv=np.unique(m,return_inverse=True); n=len(u_); M=sp.csc_matrix((np.concatenate(V),(inv[np.concatenate(R)],inv[np.concatenate(C)])),(n,n)); f=0 if loss is not None else 1
        if tie:
            out=[]
            for p,q in src: e=inv[z[q]]; b=np.zeros(n); b[inv[z[p]]]=1; out.append(sl.splu((M+sp.csc_matrix(([1e8],([e],[e])),(n,n))).tocsc()).solve(b)[inv])
            return out
        lu=sl.splu(M[f:,f:]); out=[]
        for tr in ('N','T')[:1+turned]:
            for p,q in src: b=np.zeros(n); b[inv[z[p]]]+=1; b[inv[z[q]]]-=1; x=np.zeros(n); x[f:]=lu.solve(b[f:],tr); out.append(x[inv])
        return out
    def val(s,u,k): return u[s.N+k]
    def RA(s,u,v): return ((u[s.N+1]-u[s.N+3])-(v[s.N]-v[s.N+2]))/2
def area(x,y): return .5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)
def weights():
    t=[Fr(-1),Fr(-1,2),Fr(1,2),Fr(1)]; L=[]
    for i in range(4):
        p=[Fr(1)]
        for j in range(4):
            if j!=i: p=[(p[k-1] if k else 0)/(t[i]-t[j])-(p[k]*t[j]/(t[i]-t[j]) if k<len(p) else 0) for k in range(len(p)+1)]
        L.append(p)
    def I(p,q): return sum(a*b*k*(Fr(2,i+k) if (i+k-1)%2==0 else 0) for i,a in enumerate(p) for k,b in enumerate(q) if k)   # integral of p q' over (-1,1)
    return {(i,j):(I(L[i],L[j])-I(L[j],L[i]))/2 for i in range(4) for j in range(i+1,4)}
W=weights()
def at(z,s): i=int(np.floor(s)); f=s-i; n=len(z); return z[i%n]*(1-f)+z[(i+1)%n]*f
S2=[0.,(2-2**.5)/4,(2+2**.5)/4,1.]
def few(F,u,v,ends=None,shift=0.):
    """area from two probes per gap at 14.6 and 85.4 per cent of the gap and the two gap ends; ends='pad': pad potentials; ends='film': film beside the pad"""
    x,y=u[F.rim],v[F.rim]; A=0
    for k in range(4):
        a=F.c[k]+F.h; g=(F.c[(k+1)%4]-F.h-a)%F.n; X=[at(x,a+g*q) for q in S2]; Y=[at(y,a+g*q) for q in S2]
        if ends=='pad': X[0],X[3],Y[0],Y[3]=F.val(u,k),F.val(u,(k+1)%4),F.val(v,k),F.val(v,(k+1)%4)
        A+=sum(float(w)*(X[i]*Y[j]-X[j]*Y[i]) for (i,j),w in W.items())
        b=F.c[(k+1)%4]-F.h; p=(np.arange(2*F.h+1)+b)  # under the pad: a point if the contact is good
        if ends=='film': A+=.5*(at(x,b)*at(y,b+2*F.h)-at(x,b+2*F.h)*at(y,b))
    return A
def padsonly(F,u,v): x=np.array([F.val(u,k) for k in range(4)]); y=np.array([F.val(v,k) for k in range(4)]); return area(x,y)
def crossings(x,y):
    P=x+1j*y; Q=np.roll(P,-1); ok=abs(Q-P)>1e-9*abs(P).max(); P,Q=P[ok],Q[ok]; cr=lambda a,b:(a.conjugate()*b).imag
    A=cr((Q-P)[:,None],P[None]-P[:,None])*cr((Q-P)[:,None],Q[None]-P[:,None]); return int(np.triu((A<0)&(A.T<0),2).sum())
lg=lambda c,k=6,l=6:c**rng.random((k,l)); ST=[(0,2),(1,3)]; pc=lambda z:f'{100*(min(z)-1):+.2f} to {100*(max(z)-1):+.2f}'
def shifted(F,P,d): return P[np.floor(F.cx/F.Lx*(P.shape[0]-1)+d[0]).astype(int),np.floor(F.cy/F.Ly*(P.shape[1]-1)+d[1]).astype(int)]   # patches at a random place
def vdp(a,b):
    lo,hi=1e-9*(a+b),1e3*(a+b)
    for _ in range(200): r=(lo*hi)**.5; lo,hi=(r,hi) if np.exp(-np.pi*a/r)+np.exp(-np.pi*b/r)<1 else (lo,r)
    return r
if __name__=='__main__':
    bad=0; F=Film(64,64); p8=F.pads(.125)
    print('weights for two probes per gap:',', '.join(f'w{i}{j}={w}' for (i,j),w in W.items()))
    e=[];nc=0;n3=0
    for c in (1,4,30,100):
        for a in (1e-3,.5,3.):
            for t in range(8): sx,sy=F.patch(lg(c)),F.patch(lg(c)); u,v=F.solve(sx,sy,a,p8,ST); e.append(abs(F.RA(u,v)/(a*area(u[F.rim],v[F.rim]))-1)); k=crossings(u[F.rim],v[F.rim]); nc+=k*(a<1); n3+=k*(a>1)
    print(f'A1 whole rim read, {len(e)} films, contrast 1 to 100, sigma_xy .001 to 3: largest error {max(e):.0e}; self-crossings {nc} for sigma_xy .001 and .5 (64 films), {n3} for sigma_xy 3 (32 films; made by the mesh, see the paper)'); bad+=(max(e)>1e-9)+(nc>0)
    e=[];q=[]
    for l in (1.,30.):
        for t in range(6): sx=F.patch(lg(10)); H=l*F.patch(rng.random((6,6))); u,v=F.solve(sx,sx,.1,p8,ST,loss=H); u0,v0=F.solve(sx,sx,.1,p8,ST); e.append(abs(F.RA(u,v)/(.1*area(u[F.rim],v[F.rim]))-1)); q.append(F.RA(u,v)/F.RA(u0,v0))
    print(f'A2 loss to a bath, uneven: largest error {max(e):.0e}, plain reading lowered to {min(q):.2f} of its value'); bad+=max(e)>1e-9
    g2=np.random.default_rng(21); print('A2b loss, sink held at the bath, field reversed, whole rim read: lost part of the power in per cent: error of sigma_xy in per cent')
    for l in (.01,.05,.3,1.5):
        r=[];q=[]
        for t in range(12):
            sx=F.patch(4**g2.random((6,6))); H=l*2*F.patch(g2.random((6,6))); u,v=F.solve(sx,sx,.01,p8,ST,loss=H,tie=True); w=F.solve(sx,sx,-.01,p8,ST[:1],loss=H,tie=True)[0]
            d=lambda z:z[F.N+1]-z[F.N+3]; r.append((d(u)-d(w))/2/.01/area(u[F.rim],v[F.rim])); q.append(100*(1-1e8*F.val(u,2)))
        print(f'  lost {min(q):.1f} to {max(q):.1f}: {pc(r)}')
    print('A3 contact resistance (length l in sides = contact resistance x length x sigma_xx), contrast 4, sigma_xy .5: error of sigma_xy in per cent')
    for w in (.125,.5):
        p=F.pads(w)
        for l in (.01,.1,1.):
            r={k:[] for k in 'rim pad film four'.split()}
            for t in range(20):
                sx=F.patch(lg(4)); u,v=F.solve(sx,sx,.5,p,ST,rc=l); x=F.RA(u,v)/.5
                for k,A in zip(r,(area(u[F.rim],v[F.rim]),few(F,u,v,'pad'),few(F,u,v,'film'),padsonly(F,u,v))): r[k].append(x/A)
            bad+=max(abs(np.array(r['rim'])-1))>1e-9
            print(f'  pads {w}, l={l}: whole rim of the film {max(abs(np.array(r["rim"])-1)):.0e}; pad potentials at the gap ends {pc(r["pad"])}; film beside the pads {pc(r["film"])}; pads only {pc(r["four"])}')
    print('A4 good contacts, error of sigma_xy in per cent: two probes per gap; pads only')
    for w in (.125,.25,.5,.75):
        p=F.pads(w)
        for c in (1,1.2,2,4,10):
            r=[];f=[]
            for t in range(1 if c==1 else 30): sx=F.patch(lg(c)); u,v=F.solve(sx,sx,.1,p,ST); x=F.RA(u,v)/.1; r.append(x/few(F,u,v,'pad')); f.append(x/padsonly(F,u,v))
            print(f'  pads {w}, contrast {c}: {pc(r)}; {pc(f)}')
    p5=F.pads(.5)
    for d in (1,2,4):
        r=[]
        for t in range(20): sx=F.patch(lg(4)); u,v=F.solve(sx,sx,.1,p5,ST); q=F.q[d:-d,d:-d]; R=np.r_[q[:-1,0],q[-1,:-1],q[:0:-1,-1],q[0,:0:-1]]; r.append(F.RA(u,v)/.1/area(u[R],v[R]))
        print(f'A5 curve read {d/64:.3f} side inside the edge, pads and probes included: {pc(r)}')
    print('A6 round hole in the middle, edge not read: value/truth, and with the curve of the hole subtracted (stairs of the mesh)')
    for p,w in ((p8,.125),(p5,.5)):
        for r0 in (.05,.1,.2,.3):
            H=(F.cx-.5)**2+(F.cy-.5)**2<r0**2; u,v=F.solve(np.where(H,1e-9,1),np.where(H,1e-9,1),np.where(H,0,.1),p,ST); T=F.t[H]; g=lambda z:((z[T]*F.gx[H]).sum(1),(z[T]*F.gy[H]).sum(1)); (a,b),(c,d)=g(u),g(v)
            A=area(u[F.rim],v[F.rim]); x=F.RA(u,v)/.1; print(f'  pads {w} radius {r0} (fraction {H.mean():.4f}): {x/A:.3f}; {x/(A-F.A*(a*d-b*c).sum()):.6f}')
    print('A7 sigma_xy uneven, factor 1.2 and 5, contrast of sigma_xx 4: value between smallest (0) and largest (1); value/plain mean')
    for c in (1.2,5):
        r=[];m=[]
        for t in range(40): sx=F.patch(lg(4)); P=c**rng.random((6,6)); u,v=F.solve(sx,sx,.1*F.patch(P),p5,ST); x=F.RA(u,v)/.1/area(u[F.rim],v[F.rim]); r.append((x-P.min())/(P.max()-P.min())); m.append(x/P.mean())
        print(f'  factor {c}: {min(r):.2f} to {max(r):.2f}; {min(m):.3f} to {max(m):.3f}'); bad+=min(r)<0 or max(r)>1
    r=[];s_=[]
    for t in range(200):
        if t%10==0: sx=F.patch(lg(4)); u,v=F.solve(sx,sx,.1,p5,ST); A=few(F,u,v,'pad'); s_.append(abs((u[F.N+1]-u[F.N+3])+(v[F.N]-v[F.N+2]))/4/F.RA(u,v)*.1/sx.mean())
        r.append(few(F,u*(1+.01*rng.normal(size=len(u))),v*(1+.01*rng.normal(size=len(v))),'pad')/A)
    print(f'A8 every potential, counted from a corner of the film, wrong by 1 per cent at random (pads 1/2, two probes per gap; counted from the sink: practice.py): area wrong by {100*np.std(r):.2f} per cent rms')
    print(f'A9 currents unequal by 1 per cent, pairs exchanged in the same field: Hall reading wrong by up to {max(s_):.3f} per cent x (mean sigma_xx)/sigma_xy (contrast 4)')
    print('B  usual way against the rim rule; sigma_xy .5, mean sigma_xx 5; 40 films; value/truth, smallest to largest (rms deviation in per cent)')
    G=Film(144,48,3.,1.); q=G.q; prb=[[q[0,:]],[q[-1,:]],[q[48,:1]],[q[96,:1]],[q[48,-1:]],[q[96,-1:]]]; prb=[x[0] for x in prb]; F.pads(.125); uni=None; E=Film(64,64); e5=E.pads(.5)
    f=lambda z:f'{min(z):.3f} to {max(z):.3f} ({100*np.sqrt(np.mean((np.array(z)-1)**2)):.1f})'
    for k,mean in ((3,5),(10,5),(3,.5)):
        if mean<1: print('  the same with mean sigma_xx .5')
        for c in (1,1.2,2,4,10):
            hb=[];vd=[];rr=[]
            for t in range(1 if c==1 else 40):
                sx=shifted(G,lg(c,3*k+1,k+1),rng.random(2)); sx*=mean/sx.mean(); u,v=G.solve(sx,sx,.5,prb,[(0,1)],turned=True); U=lambda z,i:z[G.N+i]
                rx=sum(U(z,2)-U(z,3)+U(z,4)-U(z,5) for z in (u,v))/4; ry=sum((U(u,i)-U(u,i+2))-(U(v,i)-U(v,i+2)) for i in (2,3))/4; hb.append(ry/(rx**2+ry**2)/.5)
                P,d=lg(c,k+1,k+1),rng.random(2); sx=shifted(F,P,d); m=mean/sx.mean(); sx=sx*m; u,v,a,b,u2,v2,a2,b2=F.solve(sx,sx,.5,p8,ST+[(0,1),(1,2)],turned=True); R=F.RA(u,v); uu,vv=E.solve(sx,sx,.5,e5,ST); U=lambda z,i:z[F.N+i]
                r=vdp((U(a,3)-U(a,2)+U(a2,3)-U(a2,2))/2,(U(b,0)-U(b,3)+U(b2,0)-U(b2,3))/2); vd.append(R/(r*r+R*R)/.5); rr.append(E.RA(uu,vv)/few(E,uu,vv,'pad')/.5)
            if c==1: uni=(vd[0],rr[0],hb[0]); print(f'  patches 1/{k}, uniform film: bar {hb[0]:.3f}, van der Pauw square with pads 1/8 {vd[0]:.3f}, rim rule, pads 1/2, two probes per gap {rr[0]:.3f}; below, bar and van der Pauw are divided by these')
            else: print(f'  patches 1/{k}, contrast {c}: bar 3:1 {f(np.array(hb)/uni[2])}; van der Pauw {f(np.array(vd)/uni[0])}; rim rule {f(rr)}')
    r=[]
    for t in range(20): sx=F.patch(lg(4)); u,v=F.solve(sx,sx,1e-3*sx.mean(),p8,ST); x=u[F.rim]; r.append(F.RA(u,v)/(x.max()-x.min()))
    print(f'H  heat, kappa_xy/kappa_xx = .001, pads 1/8, contrast 4: Hall reading {min(r):.2e} to {max(r):.2e} of the temperature difference between the heater and the sink; at 250 mK {250e3*min(r):.0f} to {250e3*max(r):.0f} microkelvin')
    a=np.ones((6,6)); a[2,2]=1.01; u,v=F.solve(1.,1.,.1*F.patch(a),p8,ST); c1=abs(F.RA(u,v)/.1/area(u[F.rim],v[F.rim])-1); u,v=F.solve(1.,1.,.1,p8,ST); c2=abs((u[F.N+1]-u[F.N+3])/.1/padsonly(F,u,v)-1)
    sx=F.patch(lg(4)); u,v=F.solve(sx,sx,.5,p8,ST); w_=F.solve(sx,sx,-.5,p8,ST); c3=F.RA(*w_)/.5/area(w_[0][F.rim],w_[1][F.rim])
    print(f'C  controls that must miss: one patch of 36 with sigma_xy 1 per cent larger {c1:.1e}; four pad values instead of the rim {c2:.2f}; field reversed, sign {c3:+.6f}'); bad+=(c1<1e-6)+(c2<.01)+(abs(c3+1)>1e-9)
    print('PASSED' if not bad else f'FAILED {bad}','| peak MB',round(peak()),'s',round(time.time()-T0)); sys.exit(bool(bad))
