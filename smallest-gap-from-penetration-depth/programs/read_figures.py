# reading of two published figures (own code, own calibration from the tick marks). argv: nickelate page png, UTe2 page png (4 px/pt), output folder
import sys,numpy as np
from PIL import Image
im=lambda f:np.asarray(Image.open(f).convert('RGB')).astype(int)
def runs(v):
    k=np.where(v)[0]; return [] if len(k)==0 else [g.mean() for g in np.split(k,np.where(np.diff(k)>1)[0]+1)]
def binned(x,y,w=.01):
    k=np.round(x/w).astype(int); return np.array([[x[k==i].mean(),np.median(y[k==i]),1.25*y[k==i].std()/np.sqrt(max(1,(k==i).sum()/12)),(k==i).sum()] for i in np.unique(k) if (k==i).sum()>=8])
a=im(sys.argv[1]); dark=a.max(2)<90; out=sys.argv[3]
for nm,ax,y1,y2,vals in (('La',82,89,426,(1.,.9)),('Pr',669,89,428,(1.,.92)),('Nd',1256,108,403,(1.,.94))):
    X0=ax+380; soft=a.max(2)<190; col=soft[1660:2078,X0+2:X0+7].sum(1)>=4; yt=np.array(runs(col))+1660
    bot=1600+482; row=(soft[2075:2080,X0-8:X0+500].sum(0)>=4); xt=np.array(runs(row))+X0-8
    ya=yt[abs(yt-1600-y1).argmin()]; yb=yt[abs(yt-1600-y2).argmin()]; xa=xt[abs(xt-X0).argmin()]; xb=xt[abs(xt-X0-474).argmin()]
    px=[];py=[]
    for x in range(int(X0+.0125*1580),int(X0+.301*1580)):
        c=dark[1600+76:1600+476,x].copy()
        if nm=='La' and x<X0+290: c[290:]=False
        r=np.where(c)[0]; z=a[1676:2076,x]; u=np.where((z[:,2]>z[:,0]+40)&(z[:,2]<190)&(abs(z[:,1]-100)<45))[0]
        if len(r)<2 or r.max()-r.min()>60: continue
        top,bot_=r.min(),r.max()                 # the blue line hides part of the points: then outer edge minus the radius 5 px
        m=(top+bot_)/2
        if len(u) and bot_<u.mean(): m=top+5
        elif len(u) and top>u.mean(): m=bot_-5
        px.append(x); py.append(m+1676)
    t=(np.array(px)-xa)/(xb-xa)*.3; rho=vals[0]+(np.array(py)-ya)*(vals[1]-vals[0])/(yb-ya)
    d=binned(t,1-rho); np.savetxt('%s/%s.txt'%(out,nm),d[:,:3],fmt='%.5f'); i=[abs(d[:,0]-q).argmin() for q in (.03,.05,.1,.2,.29)]
    print(nm,'ticks px %.1f %.1f %.1f %.1f'%(xa,xb,ya,yb),'n',len(d),' '.join('%.3f:%.4f'%tuple(d[j,:2]) for j in i),'median bin error %.5f'%np.median(d[:,2]))
a=im(sys.argv[2]); r,g,b=a[...,0],a[...,1],a[...,2]
M={'a':(r>200)&(g<110)&(b<100),'b':(b>200)&(r<130)&(g>120)&(g<205),'c':(g>170)&(r<150)&(b<110)}
dark=a.max(2)<90
for cr,x0,x1,top in (('A1',31,484,.18),('B1',697,1149,.20)):
    f=lambda g0,axis:[v for v in runs((dark[250+60:250+640,700+g0-9:700+g0+10].mean(0) if axis else dark[250+g0-9:250+g0+10,700+x0+10:700+x1-10].mean(1))>.8)]
    xa=700+x0-9+np.mean(f(x0,1)); xb=700+x1-9+np.mean(f(x1,1)); ya=250+648-9+np.mean(f(648,0)); yb=250+59-9+np.mean(f(59,0))
    for k in 'abc':
        px=[];py=[]
        for x in range(int(xa)+4,int(xb)-4):
            T=(x-xa)/(xb-xa)*.3; lo=int(ya-(.085 if cr=='A1' else .097)/top*(ya-yb)) if T<.172 else int(yb)+4
            q=np.where(M[k][lo:int(ya)+14,x])[0]
            if len(q)>3 and q.max()-q.min()<45: px.append(T); py.append((ya-lo-(q.max()+q.min())/2)/(ya-yb)*top)
        px,py=np.array(px),np.array(py); d=binned(px,1-(1+py)**-2); d=d[d[:,0]<.281]; np.savetxt('%s/UTe2_%s_%s.txt'%(out,cr,k),d[:,:3],fmt='%.5f')
        print(cr,k,'n',len(d),' '.join('%.3f:%.4f'%tuple(d[abs(d[:,0]-q).argmin(),:2]) for q in (.03,.05,.1,.2,.28)),'err %.5f'%np.median(d[:,2]))
