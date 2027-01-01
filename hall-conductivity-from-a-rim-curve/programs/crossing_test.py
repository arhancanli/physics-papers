"""Are the self-crossings of the curve in the first program made by the mesh? Same films on finer meshes, and in the second program."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, rim_rule as r, second_stream as s
def cr(x,y):
    P=x+1j*y; Q=np.roll(P,-1); idx=np.arange(len(P)); ok=abs(Q-P)>1e-9*abs(P).max(); P,Q,idx=P[ok],Q[ok],idx[ok]; c=lambda a,b:(a.conjugate()*b).imag
    A=c((Q-P)[:,None],P[None]-P[:,None])*c((Q-P)[:,None],Q[None]-P[:,None]); i,j=np.nonzero(np.triu((A<0)&(A.T<0),2)); d=np.abs(idx[i]-idx[j]); n=len(x); d=np.minimum(d,n-d)
    return len(i),(d.max()/n if len(i) else 0), (abs(P[i]-P[j]).max()/abs(P.max()-P.min()) if len(i) else 0)
worst=0; total=0
print('first program, i = isotropic, a = anisotropic, contrast, sigma_xy; for meshes of 32, 64, 128: films with crossings (of 8, 8, 3), crossings, largest distance along the rim, largest size (parts of the curve)')
for aniso in (0,1):
    for c in (1,4,30,100):
        for a in (1e-3,.5,3.):
            out=[]
            for n in (32,64,128):
                F=r.Film(n,n); p=F.pads(.125); g=np.random.default_rng(77); nf=nc=0; dm=sz=0
                for t in range(3 if n==128 else 8):
                    P,Q=c**g.random((4,4)),c**g.random((4,4)); sx=F.patch(P); sy=F.patch(Q) if aniso else sx; u,v=F.solve(sx,sy,a,p,r.ST); k,d,z=cr(u[F.rim],v[F.rim]); nf+=k>0; nc+=k; dm=max(dm,d); sz=max(sz,z)
                out.append(f'{nf} {nc} {dm:.3f} {sz:.1e}')
            worst=max(worst,sz)
            if any(o[0]!='0' for o in out): print('a' if aniso else 'i',c,a,' | '.join(out))
print('stream program, same films (4x4 patches), m=6,12,24: crossings',end=' ')
for m in (6,12,24):
    F=s.Film(.125,m); tot=0
    for c in (4,30,100):
        for a in (1e-3,.5,3.):
            g=np.random.default_rng(77)
            for t in range(3):
                P,Q=c**g.random((4,4)),c**g.random((4,4)); u,v=F.states(F.patch(P),F.patch(Q),a); k,d,z=cr(u,v); tot+=k
    total+=tot; print(m,tot,end='; ')
bad=worst>1e-3 or total>0; print(f'largest size on 128: {worst:.1e}','FAILED' if bad else 'PASSED','| peak MB',round(r.peak())); sys.exit(bool(bad))
