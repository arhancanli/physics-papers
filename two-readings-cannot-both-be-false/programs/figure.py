# the figure of the paper (needs matplotlib): left a striped film with one false zero, right the curve to read off with random films
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt; import scipy.sparse.linalg as sl; from common import *
n=96; r=np.full((n,n),100.0); 
for k in range(5): r[:,8+18*k:16+18*k]=1
A,g=square(1/r,1/r,0*r); c=[g[0,0],g[n,0],g[n,n],g[0,n]]; R=readings(A,c); v=value(*R); print('striped film: readings %.2e and %.1f r_min, van der Pauw value %.2f r_min'%(R[0],R[1],v))
b=np.zeros(g.size); b[c[0]]=1; b[c[1]]=-1; lu=sl.splu(A[1:,1:]); u=np.concatenate([[0],lu.solve(b[1:])])[g]; u-=u[n//2].mean()
plt.rcParams.update({'font.size':9,'font.family':'serif'}); f,a=plt.subplots(1,2,figsize=(6.9,3.0),gridspec_kw={'width_ratios':[1,1.35]})
a[0].imshow(np.log10(r).T,origin='lower',extent=(0,1,0,1),cmap='Greys',vmin=-.4,vmax=6); x=np.linspace(0,1,n+1); q=np.sort(np.concatenate([-np.logspace(-3,1,13),np.logspace(-3,1,13)])); a[0].contour(x,x,u.T,levels=q,colors='C0',linewidths=.7,linestyles='solid')
for (X,Y,s) in ((0,0,'1'),(1,0,'2'),(1,1,'3'),(0,1,'4')): a[0].plot(X,Y,'o',color='C3',ms=6,clip_on=False); a[0].text(X+(-.09 if X==0 else .05),Y+(-.06 if Y==0 else .01),s,fontsize=11)
a[0].set_axis_off(); a[0].set_title('equipotentials, current from 1 to 2',fontsize=9)
rng=np.random.default_rng(6); pts=[]; m=40
for i in range(400):
    s=patches(rng,m,rng.uniform(.3,4)); w=patches(rng,m,rng.uniform(.1,1)).clip(.2,5) if i%2 else 1+0*s; B,h=square(s*w,s/w,0*s); q=readings(B,[h[0,0],h[m,0],h[m,m],h[0,m]]); pts.append((q[0]*s.max(),q[1]*s.max()))
p=np.array(pts); t=np.logspace(-5,np.log10(5),400); y=-np.log(1-np.exp(-np.pi*t))/np.pi; d=a[1]; d.fill_between(t,1e-5,y,color='C3',alpha=.18,lw=0); d.plot(t,y,'C3',lw=1.4); d.plot(p[:,0],p[:,1],'.',color='.35',ms=2.5); d.plot(R[0],R[1],'*',color='C0',ms=10)
d.set_xscale('log'); d.set_yscale('log'); d.set_xlim(1e-5,2e2); d.set_ylim(1e-5,2e2); d.plot([LN2PI],[LN2PI],'o',color='C3',ms=4); d.annotate('.2206, .2206',(LN2PI,LN2PI),(.0015,.018),fontsize=8,arrowprops=dict(arrowstyle='-',lw=.6)); d.text(3e-5,2e-4,'impossible in a flat film',color='C3',fontsize=9); d.set_xlabel(r'$R_1/r_{\min}$'); d.set_ylabel(r'$R_2/r_{\min}$'); d.set_title('400 random films (dots), the film on the left (star)',fontsize=9)
print('smallest sum of the dots above the curve: largest value of the sum %.4f'%max(total(x,y,1) for x,y in p)); plt.tight_layout(); plt.savefig('../figure1.pdf')
