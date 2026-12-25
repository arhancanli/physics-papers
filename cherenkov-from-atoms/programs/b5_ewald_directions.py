import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import ewald; ewald.guard(); ewald.limit(); from ewald import *
# general direction e, average over the start point: D = sum_G (1/pi) int d^2k/(4 pi^2) Im gh^2 e(k)*(1/alpha-M(k-G))^-1 e(k), plane k.e=w/v, contour round each Bloch circle
def Ddir(e,n,w,v,r0,NG=9,nphi=8,nt=24):
    e=np.array(e,float); e/=np.linalg.norm(e); a=np.cross(e,[.3,.5,.81]); a/=np.linalg.norm(a); b=np.cross(e,a)
    q=np.arange(-NG,NG+1); G=2*pi*np.array(np.meshgrid(q,q,q,indexing='ij')).reshape(3,-1).T; c=w/v-G@e
    idx=np.where(abs(c)<n*w*.999)[0]; ai=4*pi/3+4*pi/(n*n-1); x,g=leggauss(nt); th=pi*(x+1)/2; tot=0; own=0
    for i in idx:
        s0=n*n*w*w-c[i]**2; T0,T1=.4*sqrt(s0),1.6*sqrt(s0); A=(T1-T0)/2; H=.5*sqrt(s0)
        t=T0+A*(1-np.cos(th))-1j*H*np.sin(th); dt=(A*np.sin(th)-1j*H*np.cos(th))*pi/2*g; part=0
        for ph in (np.arange(nphi)+.31)*2*pi/nphi:
            K=c[i]*e+t[:,None]*(np.cos(ph)*a+np.sin(ph)*b); k=K+G[i]; k2=(k*k).sum(1); x0=np.sqrt(k2)*r0
            gh=np.where(abs(x0)<.05,1-x0**2/10,3*(np.sin(x0)-x0*np.cos(x0))/np.where(abs(x0)<1e-9,1,x0)**3)
            ek=4*pi*(w*e-k/v)*(gh/(k2-w*w))[:,None]        # e = i ek, ek analytic, conj(e) = -i ek
            part+=((ek*np.linalg.solve(ai*I3-Mmat(K,w,r0),ek[...,None])[...,0]).sum(1)*t*dt).sum()*2*pi/nphi
        part=part.imag/(4*pi**3); tot+=part; own+=part if not G[i].any() else 0
    return len(idx),tot,own
print('v=.6 (below c/n=.6667), n=1.5, r0=.2')
for e in ([1,2**.5,3**.5],[1,(1+5**.5)/2,.1],[1,0,0],[1,2,5]):
    for w in (.05,.01) if e!=[1,2,5] else (.4,.05): N,t,o=Ddir(e,1.5,w,.6,.2); print('  dir',np.round(e,3),f'w={w}: circles {N}, D={t:.2e}')
print('v=.9, above threshold, FT .451303:',[f'{Ddir(e,1.5,.05,.9,.2)[1]:.6f}' for e in ([1,0,0],[1,2**.5,3**.5])])
print('slow, irrational direction (1,1.414,1.732), v=.05:',f'{Ddir([1,2**.5,3**.5],1.5,.05,.05,.2)[1]:.2e}')
print('MB',rss())
