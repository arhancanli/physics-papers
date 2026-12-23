# joint distribution of (C, r=w^{-1/2}) over [0,pi]^3 : rigorous bins. columns: Cmin Cmax Cbar_lo Cbar_hi rmin rmax(-1: corner bin) rbar_lo rbar_hi vol_hi
import numpy as np,sys
from flint import arb,ctx
ctx.prec=100;K=int(sys.argv[1]);pi=arb.pi();P=1e-13
x=[pi*i/K for i in range(K+1)]
f=lambda a:float(a.mid())
c=np.array([f(t.cos()) for t in x]);S2=np.array([f(t.sin()**2) for t in x]);S2[0]=S2[K]=0
cm=np.array([f((x[i+1].sin()-x[i].sin())/(x[i+1]-x[i])) for i in range(K)])
wm=np.array([f(arb(1)/2-((2*x[i+1]).sin()-(2*x[i]).sin())/(4*(x[i+1]-x[i]))) for i in range(K)])
wl=np.minimum(S2[1:],S2[:-1]);wh=np.maximum(S2[1:],S2[:-1])
if K%2==1: wh[K//2]=1.
va=((wh-wl)/2)**2
CB=np.concatenate([np.linspace(-1,.3,27),np.linspace(.32,.6,15),np.linspace(.61,1,40)]);WB=np.array([0,.004,.01,.02,.03,.05,.08,.11,.14,.18,.23,.29,.36,.45,.55,.67,.8,.95,1.1,1.3,1.5,1.7,1.9,2.1,2.35,2.6,3.0001])
acc={}
i=np.arange(K)
for a in range(K):
    b,d=np.meshgrid(np.arange(a+1),np.arange(a+1),indexing='ij');s=d<=b;b=b[s];d=d[s]
    m=np.where((b==a)&(d==a),1.,np.where((b==a)|(d==b),3.,6.))
    Cb=(cm[a]+cm[b]+cm[d])/3;Cl=(c[a+1]+c[b+1]+c[d+1])/3;Ch=(c[a]+c[b]+c[d])/3
    W=wm[a]+wm[b]+wm[d];Wl=wl[a]+wl[b]+wl[d];Wh=wh[a]+wh[b]+wh[d];V=va[a]+va[b]+va[d]
    cor=Wl<1e-9
    rl=W**-.5;rh=np.where(cor,0,rl+.375*np.maximum(Wl,1e-9)**-2.5*V)
    rh=np.where(cor,1.21/np.sin(np.pi/K),np.minimum(rh,np.maximum(Wl,1e-12)**-.5))
    ci=np.clip(np.searchsorted(CB,Cb)-1,0,len(CB)-2);wi=np.searchsorted(WB,W)-1
    isc=(wi==0)
    key=ci*100+wi
    for k in np.unique(key):
        q=key==k;mm=m[q];v=mm.sum();e=acc.setdefault(int(k),[9,-9,0,0,0,0,0,-1,0.,9.,0.])
        e[0]=min(e[0],Cl[q].min());e[1]=max(e[1],Ch[q].max());e[2]+=(mm*Cb[q]).sum();e[3]+=(mm*rl[q]).sum();e[4]+=(mm*rh[q]).sum();e[5]+=v
        e[8]+=(mm*W[q]).sum();e[9]=min(e[9],Wl[q].min());e[10]=max(e[10],Wh[q].max())
        rmn=(Wh[q]**-.5).min();rmx=1e99 if (Wl[q]<1e-9).any() else (Wl[q]**-.5).max()
        e[6]=rmn if e[6]==0 else min(e[6],rmn);e[7]=max(e[7],rmx)
tot=0
with open(sys.argv[2],'w') as o:
    for k,e in sorted(acc.items()):
        v=e[5];cb=e[2]/v;r1=e[3]/v;r2=e[4]/v;corner=(k%100==0) or e[7]>1e90;tot+=v/K**3
        o.write('%.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n'%(e[0]-P,e[1]+P,cb-P,cb+P,e[6]*(1-P),-1 if corner else e[7]*(1+P),r1*(1-P),r2*(1+P),v/K**3*(1+P),e[8]/v-P,e[8]/v+P,max(0.,e[9]-P),e[10]+P))
print(len(acc),'bins vol',tot,'mean C',sum(e[2] for e in acc.values())/K**3,'mean r',sum(e[3] for e in acc.values())/K**3,sum(e[4] for e in acc.values())/K**3)
