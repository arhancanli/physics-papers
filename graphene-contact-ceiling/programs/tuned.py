# Contacts tuned to the length of the strip exceed the limits for infinite length. How special are they?
from finite import *
w=[contacts(1,d,'MP')[0] for d in 'aabb']; test('Z and Z\' against the eliminated strip',max(abs(limitformula(d,x,c+1)-sigma(1,d,[x],c,True)[0]*(2 if d=='a' else 1)) for d,x in zip('aabb',w) for c in (1,2,3))<1e-8)
E1=np.diag([1,0]),np.diag([0,1]); print('short strips, contact -ip on the end atoms, sigma: '+', '.join('p=%d: %.4f (60 rows) %.4f (940 rows)'%(p,*(LIM*sigma(1,'a',[[-1j*p*x for x in E1]]*2,n)[0] for n in (58,938))) for p in (1,3,16)))
J=np.arange(-30,31); EN=.005*np.sinh(.26*J); best=[]; print('tuned contacts; sigma in units 4/pi; the end cells are changed, no entry of the matrices B and C above the cap')
for d,cl,cap in (('a','NP',1.5),('a','MP',1.5),('b','NP',1.5),('b','TR',1.5)):
    M=rows(d,200); f=2 if d=='a' else 1; r=sorted([climb(1,d,cl,M-2,400,0,False,cap) for _ in range(14)],key=lambda x:-x[0]); W=r[0][2]; s,F=fine(d,W,M-2); s2=recursion(d,W,M)[0]
    test('%s %s cap %s, 200 nm = %d rows'%(d,cl,cap,M),abs(s-s2)<.02*s,'sigma %.4f, second program %.4f, F %.3f, F-(1-pi sigma/6) %+.3f, reach %.1e nm'%(s,s2,F,F-1+PI/6*LIM*s,reach(d,W))); best.append((s,F,d))
    print('   same contacts at 100 400 800 3200 nm:',*['%.3f'%fine(d,W,M*q//2-2+(M-M*q//2)%3)[0] for q in (1,4,8,32)],' infinite %.3f'%fine(d,W,10**9+(M-2-10**9)%3)[0],' mean over nine neighbouring lengths %.3f'%np.mean([fine(d,W,M-6+j)[0] for j in range(9)]))
    top=KAPPA if d=='b' else 1
    for e in (1e-3,1e-2,3e-2): z=np.array([f*sigma(1,d,[change(W,e,cl)],M-2)[0] for _ in range(200)]); print('   contacts changed by %g: median %.3f, share above the ceiling %.2f'%(e,np.median(z),(z>1.01*top).mean()))
    x=recursion(d,W,M,EN/HOP); th=lambda T:np.trapezoid(x/np.cosh(EN/(2*kT*T))**2,EN)/np.trapezoid(1/np.cosh(EN/(2*kT*T))**2,EN); print('   temperature 0.1 1 4 10 K:',*['%.3f'%th(T) for T in (.1,1,4,10)],' energy .1 .3 1 3 meV (mean of both signs):',*['%.3f'%np.interp(e,EN[30:],(x[30:]+x[30::-1])/2) for e in (.1,.3,1,3)],flush=True); mem()
x=recursion('a',[-1j*E1[0],-1j*E1[1]],rows('a',200),EN/HOP); print('ordinary contact -i, across: temperature 1 4 10 K:',*['%.3f'%th(T) for T in (1,4,10)],' energy .1 .3 1 3 meV:',*['%.3f'%np.interp(e,EN[30:],x[30:]) for e in (.1,.3,1,3)])
for d in 'ab':
    for cl in ('TR','NP','MP'):
        o=[]
        for L in (100,200,400): z=np.array([sigma(1,d,contacts(1,d,cl),rows(d,L)-2+i%3) for i in range(1000)]); o.append('%d nm: largest %.4f, share above %.4f, share outside noise law %s'%(L,z[:,0].max(),(z[:,0]>1.01*(KAPPA if d=='b' else 1)).mean(),'%.3f'%((z[:,1]<1/3-.005)|(z[:,1]>1-2/3*z[:,0]+.005)).mean() if d=='a' else '-'))
        print('random contacts',d,cl,'|',' | '.join(o),flush=True)
control('sigma <= kappa 4/pi at 200 nm for every contact',max(s for s,F,d in best if d=='b')<=KAPPA); control('sigma <= 4/pi at 200 nm for every contact with the period of the lattice',best[0][0]<=1); control('F >= 1/3 at 200 nm for every contact that keeps the valleys apart',min(F for s,F,d in best if d=='a')>=1/3-1e-3)
finish()
