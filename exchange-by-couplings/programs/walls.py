# Energy of the matter fermions in classes with walls between the orientations and misplaced fluxes, at rest and in the middle of a hop.
import numpy as np
from common import *
import common
rng=np.random.default_rng(7); L=16; lat=Lat(L,L); one=np.ones((L,L))
def nwall(o): return int((o!=np.roll(o,-1,0)).sum()+(o!=np.roll(o,-1,1)).sum())
k=2*np.pi*(np.arange(L)+.5)/L; K1,K2=np.meshgrid(k,k); ux=one.copy(); uy=one.copy(); ux[-1]*=-1; uy[:,-1]*=-1
ex=-.5*np.sqrt(1+2*(1+np.cos(K1))*(1+np.cos(K2))).sum(); E0=energy(lat.A(ux,uy,one)); E0m=energy(lat.A(ux,uy,-one))
check('no flux: energy from the band formula, both orientations',abs(E0-ex)<1e-9 and abs(E0m-ex)<1e-9,'%.6f'%ex)
lo=np.linalg.svd(lat.A(ux,uy,one),compute_uv=False).min(); check('gap of the fermions >= 1',lo>1-1e-9,'%.4f'%lo)
def pats():
    for w in (1,2,4,8):
        o=one.copy(); o[3:3+w]=-1; yield 'stripe',o
        o=one.copy(); o[:,3:3+w]=-1; yield 'stripe',o
        o=one.copy(); o[3:3+w,3:3+w]=-1; yield 'island',o
    for p in (.02,.1,.3,.5): 
        for _ in range(3): yield 'random',np.where(rng.random((L,L))<p,-1.,1.)
    yield 'checkerboard',np.where((lat.X+lat.Y)%2==0,1.,-1.)
worst={}
def rec(tag,dE,D):
    worst.setdefault(tag,[]).append(dE/D)
# reference with two fluxes at (3,4),(11,4): walls may pass through them
fx,fy=ux.copy(),uy.copy(); lat.string(fy,3,11,4); W0=lat.W(fx,fy); check('two fluxes',int((W0<0).sum())==2 and W0[3,4]<0 and W0[11,4]<0)
Ef=energy(lat.A(fx,fy,one)); A=lat.A(fx,fy,one); s=np.sort(np.linalg.svd(A,compute_uv=False)); check('two zero modes, the rest >= 1',s[1]<5e-3 and s[2]>.99,'%.1e %.4f'%(s[1],s[2]))
At=lat.A(fx,fy,one,m=3.); st=np.sort(np.linalg.svd(At,compute_uv=False)); check('control: in the trivial phase (m = 3) fluxes carry no zero mode',st[0]>.5,'lowest level %.3f'%st[0])
# middle of a hop of the flux (3,4) upward over the x-bond at (3,5): bond off, link modes
hx=fx.copy(); hx[3,5]=0; site=int(lat.r[3,5])
def hopA(o,th): return lat.A(hx,fy,o,ext=(.5*np.cos(th),np.sin(th),site,'e' if o[3,5]>0 else 'f'))
Eh={t:energy(hopA(one,t)) for t in (0.,.8,np.pi/2)}
for t in Eh:
    s=np.sort(np.linalg.svd(hopA(one,t),compute_uv=False)); sm=np.sort(np.linalg.svd(hopA(-one,t),compute_uv=False))
    check('hop angle %.2f: two zero modes, gap above 0.3, same levels for both orientations'%t,s[1]<2e-2 and s[2]>.3 and np.allclose(s,sm),'%.1e %.3f'%(s[1],s[2]))
for tag,o in pats():
    D=nwall(o); rec('walls, no flux',energy(lat.A(ux,uy,o))-E0,D); rec('walls, two fluxes',energy(lat.A(fx,fy,o))-Ef,D)
    for t in Eh: rec('walls, middle of a hop',energy(hopA(o,t))-Eh[t],D)
    gx=np.where(rng.random((L,L))<.03,-1.,1.); D2=D+int((lat.W(fx*gx,fy)!=W0).sum()); rec('walls and misplaced fluxes',energy(lat.A(fx*gx,fy,o))-Ef,D2)
for _ in range(20):
    gx=np.where(rng.random((L,L))<rng.choice([.02,.2,.5]),-1.,1.); gy=np.where(rng.random((L,L))<rng.choice([.02,.2,.5]),-1.,1.); D=int((lat.W(ux*gx,uy*gy)!=1).sum())
    if D: rec('misplaced fluxes, one orientation',energy(lat.A(ux*gx,uy*gy,one))-E0,D)
    D=int((lat.W(fx*gx,fy*gy)!=W0).sum())
    if D: rec('fluxes at other places than the pinned ones',energy(lat.A(fx*gx,fy*gy,one))-Ef,D)
for t,v in worst.items(): print('  %-46s samples %3d  energy per violated label: lowest %+.4f highest %+.4f'%(t,len(v),min(v),max(v)))
low=min(min(v) for v in worst.values()); check('energy per violated label is bounded below by a small number in all samples',low>-.5,'lowest %.3f'%low)
done()
