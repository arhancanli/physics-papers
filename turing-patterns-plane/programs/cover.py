#!/usr/bin/env python3
# reads CELL lines (stab.py) or OK lines (second.py cells) and checks with 4e5 points that the zone |xi|>=xi0 is covered.  usage: cover.py xi0 lat LOG...
import sys,numpy as np
xi0=float(sys.argv[1]); lat=int(sys.argv[2]); L=[l.split() for f in sys.argv[3:] for l in open(f)]; sq=np.array([[float(x) for x in l[1:4]] for l in L if l and l[0]=='CELL']); po=np.array([[float(x) for x in l[1:5]] for l in L if l and l[0]=='OK'])
g=np.random.default_rng(5); n=400000; x=g.random(n)*.5; y=g.random(n)*(2.3 if lat else .28868); r=np.exp(g.random(n)*np.log((2.3 if lat else .5774)/xi0))*xi0; t=g.random(n)*(np.pi/2 if lat else np.pi/6)
x=np.r_[x,r*np.cos(t)]; y=np.r_[y,r*np.sin(t)]; ok=(x<=.5)&(np.hypot(x,y)>=xi0)&(lat|(y<=x/np.sqrt(3))); x,y=x[ok],y[ok]; c=np.zeros(len(x),bool); R,T=np.hypot(x,y),np.arctan2(y,x)
for a,b,h in sq: c|=(abs(x-a)<=h*(1+1e-7))&(abs(y-b)<=h*(1+1e-7))
for a,b,p,q in po: c|=(R>=a-2e-6)&(R<=b+2e-6)&(T>=p-2e-5)&(T<=q+2e-5)
print('cells %d polar %d points %d uncovered %d'%(len(sq),len(po),len(x),(~c).sum())); print('RESULT cover','PASS' if c.all() else 'FAIL')
