#!/usr/bin/env python3
# draws the figures of the paper.   usage: figures.py OUT_FOLDER FIGURE_FOLDER     (OUT_FOLDER of verify.sh after parts S1 H1 H2 and zone.py ... data/zone.npz)
import sys,os,numpy as np,matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt; from matplotlib.patches import Rectangle,Polygon,Wedge; from scipy.interpolate import griddata
o,f=sys.argv[1:3]; plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.6}); r3=np.sqrt(3)
def field(z,name,x,y):
    F=0.
    for (i,j),c in zip(z['m'],z[name]):
        if abs(c)>1e-5: F=F+c*np.cos((i+j/2)*x+j*r3/2*y)
    return F
hx,st=np.load(o+'/data/h1.npz'),np.load(o+'/data/s1.npz'); x=np.linspace(-11,11,300); X,Y=np.meshgrid(x,x)
fig=plt.figure(figsize=(6.9,2.1)); ax=[fig.add_axes(b) for b in ([.055,.14,.255,.84],[.35,.14,.255,.84],[.735,.14,.262,.84])]; cax=fig.add_axes([.62,.14,.013,.84])
for a,z,t in ((ax[0],hx,'hexagons'),(ax[1],st,'stripes')):
    im=a.imshow(field(z,'u',X,Y),extent=(-11,11,-11,11),origin='lower',cmap='cividis',vmin=0,vmax=9); a.set_title(t,fontsize=9); a.set_xlabel('$x_1$'); a.set_xticks([-10,0,10]); a.set_yticks([-10,0,10] if z is hx else [])
R=4*np.pi/3; ax[0].add_patch(Polygon([(R*np.cos(t),R*np.sin(t)) for t in np.pi/3*np.arange(6)],fill=False,ec='w',lw=1)) ; ax[0].set_ylabel('$x_2$')
cb=fig.colorbar(im,cax=cax); cb.set_label('$u$',rotation=0,labelpad=4); t=np.linspace(-2*np.pi,2*np.pi,500); a=ax[2]
a.plot(t,field(st,'u',t,0*t),'-',c='#b35806',label='$u$, stripes'); a.plot(t,field(hx,'u',t,0*t),'--',c='#b35806',label='$u$, hexagons'); a.plot(t,field(st,'v',t,0*t),'-',c='#2166ac',label='$v$, stripes'); a.plot(t,field(hx,'v',t,0*t),'--',c='#2166ac',label='$v$, hexagons'); a.set_ylim(0,28); a.set_xlabel('$x_1$ (with $x_2=0$)'); a.legend(fontsize=6,frameon=False,loc='upper center',ncol=2,columnspacing=.6,handlelength=1.5)
fig.savefig(f+'/patterns.pdf',bbox_inches='tight'); plt.close()
c,d,S,a0=.6,1.07,301.,16.
def g(phi,k):
    u=(a0/5-phi)/c; w=1/(1+u*u); v=a0*(1+u*u)/(5*u); A=v*w*(1-2*u*u*w); B=u*w; q=k*k; T=-c-4*A-q-S*B-S*d*q; D=(c+4*A+q)*S*(B+d*q)+4*B*S*(c-A); return (T/2+np.sqrt((T*T/4-D).astype(complex))).real
fig,ax=plt.subplots(1,2,figsize=(6.6,2.2)); k=np.linspace(0,2,1500); ph=np.linspace(-.4,2.7,320); G=np.array([g(p,k[40:]).max() for p in ph])
ax[0].plot(ph,G,c='k',lw=1); ax[0].axhline(0,c='gray',lw=.5); ax[0].axvline(0,c='#b35806',lw=1,ls='--'); ax[0].annotate('this paper',(0,.034),(.45,-.09),fontsize=8,arrowprops=dict(arrowstyle='-',lw=.5)); ax[0].set_xlabel(r'light intensity $\varphi$'); ax[0].set_ylabel('largest growth rate'); ax[0].set_ylim(-.15,.75)
ax[1].plot(k,g(0.,k),c='k',lw=1); ax[1].axhline(0,c='gray',lw=.5); ax[1].axvline(1,c='#b35806',lw=1,ls='--'); ax[1].set_xlim(0,1.6); ax[1].set_ylim(-.35,.08); ax[1].set_xlabel(r'wave number $k$, at $\varphi=0$'); ax[1].set_ylabel('growth rate'); fig.tight_layout(); fig.savefig(f+'/uniform.pdf',bbox_inches='tight'); plt.close()
z=np.load(o+'/data/zone.npz'); fig,ax=plt.subplots(1,2,figsize=(6.6,2.9)); n=360; x=np.linspace(-.52,.52,n); y=np.linspace(-.6,.6,n); X,Y=np.meshgrid(x,y); th=np.arctan2(Y,X)%(np.pi/3); th=np.minimum(th,np.pi/3-th); R=np.hypot(X,Y); A,B=R*np.cos(th),R*np.sin(th); ins=A<=.5
H=np.r_[z['H'],[[0,0]]]; h=np.r_[z['h'],0.]; H=np.r_[H,H*[1,-1]]; h=np.r_[h,h]; Z=np.where(ins,griddata(H,h,(np.minimum(A,.4999),B),method='cubic'),np.nan); lv=[-.12,-.08,-.04,-.02,-.01]
im=ax[0].contourf(X,Y,Z,levels=np.linspace(-.26,0,27),cmap='viridis',extend='min'); cs=ax[0].contour(X,Y,Z,levels=lv,colors='w',linewidths=.5); ax[0].clabel(cs,fontsize=5.5,fmt='%g'); ax[0].add_patch(Polygon([(1/r3*np.cos(t),1/r3*np.sin(t)) for t in np.pi/3*np.arange(6)+np.pi/6],fill=False,ec='k',lw=.8)); ax[0].plot([0,.5,.5,0],[0,0,.5/r3,0],c='r',lw=.8); ax[0].set_aspect('equal'); ax[0].set_title('hexagons',fontsize=9); ax[0].set_xlabel(r'$\xi_1$'); ax[0].set_ylabel(r'$\xi_2$'); fig.colorbar(im,ax=ax[0],fraction=.05)
X,Y=np.r_[-z['X'][:0:-1],z['X']],np.r_[-z['Y'][:0:-1],z['Y']]; s=z['s']; s=np.r_[s[:0:-1],s]; s=np.c_[s[:,:0:-1],s]
im=ax[1].contourf(X,Y,s.T,levels=np.linspace(-1.2,0,25),cmap='viridis',extend='min'); cs=ax[1].contour(X,Y,s.T,levels=[-1,-.8,-.6,-.4,-.2,-.1,-.05,-.01],colors='w',linewidths=.5); ax[1].clabel(cs,fontsize=5.5,fmt='%g'); ax[1].set_title('stripes',fontsize=9); ax[1].set_xlabel(r'$\xi_1$'); ax[1].set_ylabel(r'$\xi_2$'); fig.colorbar(im,ax=ax[1],fraction=.05); fig.tight_layout(); fig.savefig(f+'/spectrum.pdf',bbox_inches='tight'); plt.close()
fig,ax=plt.subplots(1,2,figsize=(6.6,2.1)); L=lambda s,w: [[float(t) for t in l.split()[1:5]] if w=='OK' else [float(t) for t in l.split()[1:4]] for i in range(1,6) for l in open('%s/logs/%s_cells%d.log'%(o,s,i)) if l.startswith(w+' ')]
q=L('H1','CELL'); p=L('H2','OK')
for a,b,r in q: ax[0].add_patch(Rectangle((a-r,b-r),2*r,2*r,fc='#c6dbef',ec='#08306b',lw=.35))
for a,b,t,s in p: ax[1].add_patch(Wedge((0,0),b,np.degrees(t),np.degrees(s),width=b-a,fc='#fdd0a2',ec='#7f2704',lw=.35))
for a,t in zip(ax,('program 1, %d cells'%len(q),'program 2, %d cells'%len(p))): a.plot([0,.5,.5,0],[0,0,.5/r3,0],c='r',lw=.9); a.set_xlim(-.01,.6); a.set_ylim(-.02,.33); a.set_aspect('equal'); a.set_title(t,fontsize=9); a.set_xlabel(r'$\xi_1$')
ax[0].set_ylabel(r'$\xi_2$'); fig.tight_layout(); fig.savefig(f+'/cells.pdf',bbox_inches='tight'); plt.close(); print('RESULT figures done')
