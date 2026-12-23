# Program D, bins in momentum space: joint law of (C, w, r=w^{-1/2}) on [0,pi]^d from cubes of side pi/K.  Sums of fewer than 10^7 doubles, padded by 10^-9.  usage: bins_d.py d K outfile
import sys,numpy as np
d,K,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3];h=np.pi/K;x=np.arange(K+1)*h
c=np.cos(x);s2=np.sin(x)**2;s2[0]=s2[K]=0;s=np.sin(x);s[0]=s[K]=0
cm=(s[1:]-s[:-1])/h;wm=.5-(np.sin(2*x[1:])-np.sin(2*x[:-1]))/(4*h);cs=(s[1:]**3-s[:-1]**3)/(3*h)
lo=np.minimum(s2[1:],s2[:-1]);hi=np.maximum(s2[1:],s2[:-1]);
if K%2: hi[K//2]=1
va=((hi-lo)/2)**2;PAD=1e-9
CE=np.concatenate([np.linspace(-1.0001,-.3,36),np.linspace(-.28,.3,30),np.linspace(.31,.8,50),np.linspace(.805,1.0001,40)])
WE=np.concatenate([[0],np.geomspace(.0015,.2,20),np.linspace(.22,d+.0001,56)]) if d==3 else np.concatenate([[0],np.geomspace(.0004,.2,20),np.linspace(.225,2.0001,30)])
if len(sys.argv)>4: CE=np.concatenate([np.linspace(-1.0001,-.2,9),np.linspace(-.1,.4,8),np.linspace(.45,1.0001,18)]);WE=np.concatenate([[0],np.geomspace(.004,.2,8),np.linspace(.3,d+.0001,11)])
acc={}
for a in range(K):
    if d==3: b,e=np.meshgrid(np.arange(a+1),np.arange(a+1),indexing='ij');q=e<=b;b,e=b[q],e[q];I=[np.full(b.shape,a),b,e];mult=np.where((b==a)&(e==a),1.,np.where((b==a)|(e==b),3.,6.))
    else: b=np.arange(a+1);I=[np.full(b.shape,a),b];mult=np.where(b==a,1.,2.)
    Cb=sum(cm[i] for i in I)/d;Cl=sum(c[i+1] for i in I)/d;Ch=sum(c[i] for i in I)/d;W=sum(wm[i] for i in I);Wl=sum(lo[i] for i in I);Wh=sum(hi[i] for i in I);V=sum(va[i] for i in I)
    CW=(sum(cm[i] for i in I)*W+sum(cs[i]-cm[i]*wm[i] for i in I))/d
    cor=np.all([(i==0)|(i==K-1) for i in I],axis=0)
    with np.errstate(all='ignore'): r1=W**-.5;r2=np.where(cor,(1.190039 if d==3 else 1.762748)/np.sin(h),np.minimum(Wl**-.5,W**-.5+.375*Wl**-2.5*V));rx=np.where(cor,np.inf,Wl**-.5)
    r2=np.maximum(r2,r1);rn=Wh**-.5
    cv=np.where(cor,0,(Ch-Cl)*(rx-rn)/4);cv=np.where(np.isfinite(cv),cv,0)
    pr=[Cb*r1,Cb*r2];p1=np.minimum(*pr)-cv;p2=np.maximum(*pr)+cv
    key=np.searchsorted(CE,Cb)*1000+np.searchsorted(WE,W);key=np.where(cor,10**6+np.round(Cb*10).astype(int)*10+50,key)
    for k in np.unique(key):
        q=key==k;m=mult[q];v=m.sum();z=acc.setdefault(int(k),[9,-9,9,-9,9e9,0]+[0.]*7)
        z[0]=min(z[0],Cl[q].min());z[1]=max(z[1],Ch[q].max());z[2]=min(z[2],Wl[q].min());z[3]=max(z[3],Wh[q].max());z[4]=min(z[4],rn[q].min());z[5]=max(z[5],rx[q].max())
        for j,A in enumerate((Cb,W,r1,r2,CW,p1,p2)): z[6+j]+=(m*A[q]).sum()
        if len(z)==13: z.append(0.)
        z[13]+=v
R=np.array([v for k,v in sorted(acc.items())]);vol=R[:,13]/K**d;Z=R[:,6:13]/R[:,13:14]
o=np.c_[R[:,0]-PAD,R[:,1]+PAD,np.maximum(R[:,2]-PAD,0),R[:,3]+PAD,R[:,4]*(1-PAD),R[:,5]*(1+PAD),Z[:,0]-PAD,Z[:,0]+PAD,Z[:,1]-PAD,Z[:,1]+PAD,Z[:,2]*(1-PAD),Z[:,3]*(1+PAD),Z[:,4]-PAD,Z[:,4]+PAD,Z[:,5]-PAD*Z[:,3],Z[:,6]+PAD*Z[:,3],vol]
np.save(out,o);print('bins',len(o),'corner bins',int(np.isinf(o[:,5]).sum()),'vol',repr(vol.sum()),'mean C',(vol*Z[:,0]).sum(),'mean w',(vol*Z[:,1]).sum(),'mean r in [%.6f,%.6f]'%((vol*Z[:,2]).sum(),(vol*Z[:,3]).sum()),'mean Cr [%.6f,%.6f]'%((vol*Z[:,5]).sum(),(vol*Z[:,6]).sum()))
