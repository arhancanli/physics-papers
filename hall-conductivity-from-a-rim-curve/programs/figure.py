"""Figure of the paper and the example file of rim_area.py: a film with sigma_xy = 0.5 e^2/h and uneven sigma_xx."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rim_rule import *
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'axes.spines.top':False,'axes.spines.right':False}); g=np.random.default_rng(8)
F=Film(96,96); p=F.pads(.5); P=10**g.random((6,6)); P*=5/P.mean(); sx=F.patch(P); u,v=F.solve(sx,sx,.5,p,ST); x,y=u[F.rim],v[F.rim]; x0=(F.val(u,0)+F.val(u,2))/2; y0=(F.val(v,1)+F.val(v,3))/2
fig,ax=plt.subplots(1,2,figsize=(6.6,2.25),gridspec_kw={'width_ratios':[1.12,1]})
im=ax[0].imshow(P.T,origin='lower',extent=(0,1,0,1),cmap='Greys',alpha=.55,vmin=0); n=F.nx+1; X=np.linspace(0,1,n); 
ax[0].contour(X,X,u[:F.N].reshape(n,n).T,11,colors='#1f5fa8',linewidths=.6,linestyles='solid'); ax[0].contour(X,X,v[:F.N].reshape(n,n).T,11,colors='#c0392b',linewidths=.6,linestyles='solid')
w=.045
for k,(a,b,c,d,tx,ty) in enumerate([(-w,.25,w,.5,-.1,.5),(.25,-w,.5,w,.5,-.11),(1,.25,w,.5,1.1,.5),(.25,1,.5,w,.5,1.1)]): ax[0].add_patch(plt.Rectangle((a,b),c,d,color='#c9a227',clip_on=False)); ax[0].text(tx,ty,str(k+1),ha='center',va='center',fontweight='bold')
def rimxy(s): i=F.rim[int(round(s))%F.n]; return F.X[i],F.Y[i]
pts=[];pr=[]
for k in range(4):
    a=F.c[k]+F.h; gp=(F.c[(k+1)%4]-F.h-a)%F.n
    for q in S2: pts.append((at(x,a+gp*q),at(y,a+gp*q)))
    for q in S2[1:3]: pr.append(rimxy(a+gp*q))
ax[0].plot(*zip(*pr),'o',ms=3.6,color='k',clip_on=False,zorder=5); ax[0].set_xlim(-.13,1.13); ax[0].set_ylim(-.15,1.15); ax[0].axis('off'); fig.colorbar(im,ax=ax[0],shrink=.75,label=r'$\sigma_{xx}$ ($e^2/h$)')
ax[1].fill(x-x0,y-y0,color='#dfe9f5'); ax[1].plot(np.r_[x,x[0]]-x0,np.r_[y,y[0]]-y0,color='#1f5fa8',lw=1.4); q=np.array(pts)-[x0,y0]; c=q[[0,4,8,12]]; c=np.r_[c,c[:1]]; ax[1].plot(c[:,0],c[:,1],'--',lw=.8,color='grey')
ax[1].plot(*q[[i for i in range(16) if i%4 in (1,2)]].T,'o',ms=3.6,color='k'); ax[1].plot(*q[[0,4,8,12]].T,'s',ms=5.5,color='#c9a227')
for k,(dx,dy) in zip(range(4),[(1,0),(0,1),(-1,0),(0,-1)]): ax[1].annotate(str(k+1),q[4*k],xytext=(9*dx,9*dy),textcoords='offset points',ha='center',va='center',fontweight='bold')
ax[1].set_xlabel(r"$u$ (current $1\to3$), $h/e^2$"); ax[1].set_ylabel(r"$u'$ (current $2\to4$), $h/e^2$"); ax[1].text(0,0,'area',ha='center',va='center'); ax[1].margins(.13); ax[1].set_xticks([-.1,0,.1]); ax[1].set_yticks([-.1,0,.1])
fig.tight_layout(); fig.savefig(sys.argv[1],metadata={'CreationDate':None}); A=area(x,y); RA=F.RA(u,v); h=25812.80745; I=1e-6
print(f'reading R_A {RA:.6f} h/e^2, area {A:.6f} (h/e^2)^2, ratio {RA/A:.6f}; two probes per gap {RA/few(F,u,v,"pad"):.4f}; pads only {RA/padsonly(F,u,v):.4f}; sigma_xx {P.min():.2f} to {P.max():.2f}; crossings {crossings(x,y)}')
with open(sys.argv[2],'w') as f:
    f.write("# computed film of the figure: sigma_xy = 0.5 e^2/h, sigma_xx uneven; currents 1 microampere; truth 1.93702e-05 per ohm\n"); f.write(f'{I} {I} {RA*h*I:.7e}\n'); [f.write(f'{(a-x0)*h*I:.6e} {(b-y0)*h*I:.6e}\n') for a,b in pts]
