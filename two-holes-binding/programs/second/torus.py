# Test of the one-hole inequality on the real 40x40 torus: ordinary spins S^z=+-1/2, energies from S^z S^z - n n/4, hops by moving spins.
# 9000 configurations: walks of the hole, flipped rectangles up to 20x20, stripes around the torus, ferromagnetic discs, random spins,
# far flipped sites, both Neel states. A single violated inequality ends the program with an error. A test, not part of the proof.
import sys,random
import numpy as np
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import onehole; ns=vars(onehole)
L=40; idx,brk0,hopb=ns['idx'],ns['brk'],ns['hop']; H,S=ns['H'],ns['S']; BM=ns['BM']; rng=random.Random(11)
yy,xx=np.mgrid[0:L,0:L]; NE=np.where((xx+yy)%2==0,1,-1)
def V(s,J): # s=+-1 spins, 0 at the hole; S^z=s/2; energy above the Neel state
    e=0
    for ax in (0,1): t=np.roll(s,-1,ax); e+=np.sum(s*t)/4-np.sum((s!=0)*(t!=0))/4
    return J*(e+L*L)      # Neel: 2L^2 bonds * (-1/2)
def phi(s,h,u,g):
    d=(s*NE==-1)
    b=0
    for ax in (0,1): t=np.roll(s,-1,ax); b+=int(np.sum(s*t==1))   # parallel neighbours = broken
    n=int(d.sum())
    if n>(L*L)//2: d=(s*NE==1); n=L*L-1-n
    if n<=24:
        F=0; ok=True
        for y,x in zip(*np.nonzero(d)):
            a=(x-h[1]+20)%L-20; c=(y-h[0]+20)%L-20
            if max(abs(a),abs(c))>18: ok=False; break
            F|=1<<(H+int(a)+S*int(c))
        if ok and F in idx: return u[idx[F]],b,True
    return g[min(b,BM)],b,False
def hops(s,h):
    for dy,dx in ((0,1),(1,0),(0,-1),(-1,0)):
        k=((h[0]+dy)%L,(h[1]+dx)%L); t=s.copy(); t[h]=s[k]; t[k]=0; yield t,k
def sample():
    s=NE*rng.choice((1,-1)); s=s.copy(); kind=rng.randrange(7); h=(rng.randrange(L),rng.randrange(L))
    if kind==1:  # few flipped sites near the hole
        for _ in range(rng.randint(1,5)): y,x=(h[0]+rng.randint(-3,3))%L,(h[1]+rng.randint(-3,3))%L; s[y,x]*=-1
    if kind==2:  # flipped rectangle (domain), also large ones, near the hole
        a,b=rng.randint(1,20),rng.randint(1,20); y0,x0=h[0]+rng.randint(-a,1),h[1]+rng.randint(-b,1)
        for i in range(a):
            for j in range(b): s[(y0+i)%L,(x0+j)%L]*=-1
    if kind==3: # stripe around the torus
        w=rng.randint(1,30); s[[(h[0]+i)%L for i in range(w)],:]*=-1
    if kind==4: # ferromagnetic disc
        r=rng.randint(1,8); m=((yy-h[0]+20)%L-20)**2+((xx-h[1]+20)%L-20)**2<=r*r; s[m]=1
    if kind==5: s=np.array([[rng.choice((1,-1)) for _ in range(L)] for _ in range(L)])
    if kind==6: # one far plaquette/site
        y,x=rng.randrange(L),rng.randrange(L); s[y,x]*=-1
        if rng.random()<.5: s[y,(x+1)%L]*=-1
    s[h]=0
    for _ in range(rng.choice((0,0,1,2,3,5,8,10,14))): s,h=rng.choice(list(hops(s,h)))
    return s,h,kind
pool=[sample() for _ in range(9000)]
for j,e in ((400,-16340),(300,-20300),(500,-12790)):
    pr=ns['prove'](j,e); assert pr[1]; u,g=ns['LAST']; worst=1e9; cnt={}; J=j/1e3; E=e/1e4
    for s,h,kind in pool:
        p,b,inn=phi(s,h,u,g); v=V(s,J); assert abs(v-(2*J+J*b/2))<1e-9
        q=sum(phi(t,k,u,g)[0] for t,k in hops(s,h)); sl=(v-E)-q/p; worst=min(worst,sl); c=cnt.setdefault((kind,inn),[0,9e9]); c[0]+=1; c[1]=min(c[1],sl)
    print('J',J,'samples',len(pool),'smallest slack %.3e'%worst,'inside/outside I:',sum(v[0] for k,v in cnt.items() if k[1]),sum(v[0] for k,v in cnt.items() if not k[1]),flush=True); assert worst>-1e-9
print('RESULT True')
