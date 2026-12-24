"""Check program: the strain bound s(y)+D(U+u_l) >= 0, additive form of the lemma, floating point with a bound for the rounding errors. strain.py [POINTS PER DEGREE]"""
from op import *
pi=arb.pi();T0=time.time();cfg=dict(cut=(15,23,50),s=[.9244,.9429,-4.2058,10.5561,-6.8495],smax=1.6013);C={k:v for k,v in load(DATA+'fold.npz')[1].items() if inside(k,cfg['cut'])};L,N,J=[max(k[i] for k in C) for i in (1,2,3)]
d=max(J+2,8);fac=int(sys.argv[1]) if len(sys.argv)>1 else 48;Mx,Mz,My=2*(fac*L//2),fac*N,2*(fac*d//4);sig=(1-math.cos(math.pi*L/Mx))+(1-math.cos(math.pi*N/Mz))+(1-math.cos(math.pi*d/(2*My)));Sg=3.6;eta=Sg*sig/(2*(1-sig))+1e-8
nod=[(pi*k/My).cos() for k in range(My//2+1)];F=prof(J+1,nod);y=np.array([float(t.mid()) for t in nod]);P,R=np.arange(-L,L+1),np.arange(-N,N+1);ex=np.exp(2j*np.pi*np.outer(np.arange(Mx//2),P)/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),R)/Mz);ok=True;ea=0.;mn=9.;assert J+3+4*(2*L+1+2*N+1)+40<1500
for i in range(0,len(y),24):
    c=slice(i,i+24);Va,Da=fourier(C,F[:,:,c],True,y[c]);ea=max(ea,gam(1500)*4*max((al*abs(P)[:,None,None,None]*Va).sum((0,1)).max(),Da.sum((0,1)).max(),(ga*abs(R)[None,:,None,None]*Va).sum((0,1)).max()));V,D=fourier(C,F[:,:,c],False,y[c]);G=[1j*al*P[:,None,None,None]*V,D,1j*ga*R[None,:,None,None]*V]
    for q in range(V.shape[3]):
        s=fl(sum(arb(float(a))*nod[i+q]**(2*b) for b,a in enumerate(cfg['s'])));g=[[(ex@G[a][:,:,k,q]@ez.T).real for k in range(3)] for a in range(3)]
        for sg,sh in ((1.,s-eta),(-1.,Sg-1e-8-s)):
            m=lambda i,k:.5*sg*(g[i][k]+g[k][i])+(sh if i==k else 0.);a,b,e,p,r,t=m(0,0),m(1,1),m(2,2),m(0,1),m(0,2),m(1,2);w=min(a.min(),(a*b-p*p).min(),(a*(b*e-t*t)-p*(p*e-t*r)+r*(p*t-b*r)).min());ok&=bool(w>1e-9);mn=min(mn,w) if sg>0 else mn
    chk()
ok&=ea<1e-9;sm=max(float((sum(arb(float(c))*arb((2*k+1)/65536.,1/65536.)**(2*i) for i,c in enumerate(cfg['s']))).upper()) for k in range(32768));ok&=sm<=cfg['smax']
print('RESULT check strain %s: grid %dx%dx%d, eta %.5f, smallest minor %.2e, float error %.1e, sup s <= %.4f, %.0fs %.0fMB'%('OK' if ok else 'FAIL',Mx//2,Mz,len(y),eta,mn,ea,sm,time.time()-T0,mem()))
