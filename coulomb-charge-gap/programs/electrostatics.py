# Tests of Section 6 and of Step 3 in Section 7 of the paper with random charges, in space and on the torus. Floating point.
import itertools, math, resource, sys
import numpy as np
rng=np.random.default_rng(5); ok=True; erf=np.vectorize(math.erf); erfc=np.vectorize(math.erfc)
def smeared(z,a):             # potential energy of two unit charges spread over balls of radius a at distance z
    s=np.minimum(z/a,2.); return np.where(z>=2*a,1/np.maximum(z,1e-300),(6/5-s*s/2+3*s**3/16-s**5/160)/a)
def ball(n,a): v=rng.normal(size=(n,3)); return v/np.linalg.norm(v,axis=1)[:,None]*a*rng.random((n,1))**(1/3)
for z in (0.,.4,1.1,1.7,2.5):
    m=np.mean([(1/np.linalg.norm(ball(20000,1.)+np.array([z,0,0])-ball(20000,1.),axis=1)).mean() for _ in range(12)]); e=float(smeared(np.array(z),1.)); ok&=abs(m-e)<8e-3; print('SMEARED z=%.1f: formula %.4f, random points %.4f'%(z,e,m))
zz=np.linspace(1e-3,3,3000); r=1/zz-smeared(zz,1.); ok&=r.min()>-1e-12; print('REMAINDER min r(z) = %.1e, largest value of the smeared potential %.4f = 6/5'%(r.min(),smeared(zz,1.).max()))
class Torus:                  # Ewald form of the periodic Coulomb potential with mean zero
    def __init__(s,B):
        s.B=B; s.al=2.5/B; g=range(-2,3); s.im=np.array(list(itertools.product(g,g,g)))*B; k=np.array([q for q in itertools.product(range(-6,7),repeat=3) if q!=(0,0,0)])*2*np.pi/B
        k2=(k**2).sum(1); m=np.exp(-k2/4/s.al**2)/k2; s.k=k[m>1e-14]; s.w=4*np.pi*m[m>1e-14]/B**3; d=np.linalg.norm(s.im,axis=1); d=d[d>0]
        s.xi=(erfc(s.al*d)/d).sum()+s.w.sum()-2*s.al/np.sqrt(np.pi)-np.pi/(s.al**2*B**3)
    def G(s,z): z=np.atleast_2d(z); d=np.linalg.norm(z[:,None,:]+s.im[None],axis=2); return (erfc(s.al*d)/d).sum(1)+np.cos(z@s.k.T)@s.w-np.pi/(s.al**2*s.B**3)
T=Torus(3.); a=.3; z=np.array([.9,.5,-.3]); m=np.concatenate([T.G(z+ball(500,a)-ball(500,a)) for _ in range(8)]); e=T.G(z)[0]+4*np.pi*a*a/5/27; err=m.std()/len(m)**.5
ok&=abs(m.mean()-e)<5*err and abs(T.xi*3+2.8373)<1e-3; print('TORUS mean over two balls %.4f +- %.4f, formula %.4f; own images: xi times side = %.5f'%(m.mean(),err,e,T.xi*3))
R=1.; r0=R/24; a=r0/4
def sector(torus,n):          # random sector: exact interaction energy minus the lower bound of Step 3 (without kinetic energy)
    pos=np.array(list(itertools.product(range(n),repeat=3)),float)*R; L=n*R; t=Torus(L) if torus else None; ca=4*np.pi*a*a/5/L**3 if torus else 0.; xi=t.xi if torus else 0.
    wrap=(lambda d:(d+L/2)%L-L/2) if torus else (lambda d:d); G=(lambda d:t.G(wrap(d))) if torus else (lambda d:1/np.linalg.norm(d,axis=1))
    y,q,cell,neutral=[],[],[],[]
    for c,k in enumerate(rng.choice([0,1,2,2,2,3,4,5],size=len(pos))):
        el=pos[c]+ball(k,2*r0)*rng.choice([1.,.2,.03])
        if k==2: neutral.append((pos[c],el))
        else: y+=[pos[c],*el]; q+=[2.]+[-1.]*k; cell+=[c]*(k+1)
    free=rng.integers(0,5); u=0
    while u<free:
        v=rng.normal(size=3); p=pos[rng.integers(len(pos))]+v/np.linalg.norm(v)*r0*(1+1.2*rng.random()) if rng.random()<.6 else (rng.random(3)*n-.5)*R
        if np.linalg.norm(wrap(p-pos),axis=1).min()>=r0: y.append(p); q.append(-1.); u+=1; cell.append(-u)
    if not y: return None
    y,q=np.array(y),np.array(q); Q=q.sum()
    def smooth(d):            # G smeared twice = G + c_a outside 2a
        d=wrap(np.atleast_2d(d)); z=np.linalg.norm(d,axis=1); out=np.zeros(len(d)); far=z>=2*a
        if far.any(): out[far]=G(d[far])+ca
        if (~far).any():
            dd=np.where(z[~far][:,None]<1e-9,d[~far]+1e-5,d[~far]); out[~far]=smeared(z[~far],a)+(t.G(dd)-1/np.linalg.norm(dd,axis=1)+ca if torus else 0.)
        return out
    P=np.array(list(y)+[x for p,el in neutral for x in (p,*el)]); e=np.array(list(q)+[2.,-1.,-1.]*len(neutral)); i,j=np.triu_indices(len(e),1); g=e[i]*e[j]*G(P[i]-P[j]); s=i>=len(q)
    exact=g.sum()+xi/2*(e**2).sum()-g[s].sum()-xi/2*(e[len(q):]**2).sum()      # the energy among the neutral atoms is taken out
    I,J=(k.ravel() for k in np.indices((len(q),len(q)))); D=(q[I]*q[J]*smooth(y[I]-y[J])).sum(); low=D/2-3/(5*a)*(q**2).sum()-ca*Q*Q/2
    for u in range(len(q)):
        for w in range(u+1,len(q)):
            z=np.linalg.norm(wrap(y[u]-y[w]))
            if cell[u]==cell[w] and z<2*a: low+=q[u]*q[w]*(1/z-smeared(z,a))
    f=lambda x:(q*smooth(x-y)).sum(); low+=sum(2*f(p)-f(el[0])-f(el[1]) for p,el in neutral); F2=0.; h=1e-4*r0
    for p in pos: F2+=max(sum(((f(x+h*b)-f(x-h*b))/2/h)**2 for b in np.eye(3)) for x in (p,*(p+ball(10,2*r0))))
    return (exact-low)*r0,F2*a**3/(3*D),D*r0
for torus,n,k in ((False,2,40),(False,3,8),(True,2,10)):
    v=np.array([s for s in (sector(torus,n) for _ in range(k)) if s]); ok&=v[:,0].min()>-1e-6 and v[:,1].max()<=1 and v[:,2].min()>0
    print('SECTORS %s n=%d: %d cases, smallest (energy - bound) r0 = %.1e, largest sum F^2 a^3/(3D) = %.3f, smallest D r0 = %.1f'%('torus' if torus else 'space',n,len(v),v[:,0].min(),v[:,1].max(),v[:,2].min()))
print('RESULT',('PASS' if ok else 'FAIL')); m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; print('memory %d MB'%(m/(1e6 if sys.platform=='darwin' else 1e3)),file=sys.stderr)
