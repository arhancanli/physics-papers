"""Check program: Sobolev constant, final inequality of the existence proof, strain check (arb for the constants; strain in floating point with absolute-value bound), size of the coupling <z,T>"""
from op import *
pi=arb.pi();a_,g_=arb(57)/50,arb(5)/2;Lx,Lz=2*pi/a_,2*pi/g_
def beta(h1,h2): S=4/(3*(2*pi*pi)**(arb(2)/3));X,Z=Lx+2*h1/3,Lz+2*h2/3;f=S*(X*Z+(2/h1*Z+2/h2*X)*4/pi**2)/(Lx*Lz)**(arb(1)/3);return (2/pi).sqrt()*f**(arb(3)/4)
bst=min((float(beta(arb(i)/20,arb(j)/20).mid()),i,j) for i in range(10,80) for j in range(10,80));B=beta(arb(bst[1])/20,arb(bst[2])/20);print('beta',B.str(9),'ramps',bst[1]/20,bst[2]/20,' Sobolev constant S3',(4/(3*(2*pi*pi)**(arb(2)/3))).str(9))
def final(name,kap,c,o,b=B):
    A=lambda v:arb(repr(float(v)))*(1+arb(0,1e-9));Re=arb(250);th=arb('1898.4');kap,c=A(kap),A(c*(1+1e-6));p=4/pi*Re*A(o['w']);pp=p+th*(A(o['ra'])*(A(o['nb'])+A(o['rb']))+A(o['na'])*A(o['rb']));k1=kap-pp-2*c*pp**2;t=(-1+(1+4*c*kap).sqrt())/(2*c)-pp;X=th/(1+th*A(o['mu']));Y=A(o['d'])/k1+(2*c/k1).sqrt()*A(o['PF'])+X*A(1.000001)*A(o['psF']);C2=Re*b*(1/t+X*A(1.000001)**2);q=4*Y*C2;r=2*Y/(1+(1-q).sqrt())
    print('  %s: p %s p\' %s kappa\' %s t\' %s Y %s C2 %s  4YC2 %s  radius %s uniqueness %s'%((name,)+tuple(v.str(7,radius=False) for v in (p,pp,k1,t,Y,C2,q,r,1/(2*C2)))));return q
o1=dict(w=4.548e-5,ra=2.62e-4,nb=.022983,rb=5.89e-5,na=.022952,mu=.022951179,d=1.813e-7,PF=2.0e-11,psF=9.12e-12)
if __name__=='__main__':
    cfg=dict(cut=(10,15,34),Lam=330.9,kappa=.12,c=30.,theta=1898.4,s=[.8472,.2743,1.1249,-1.122],smax=1.2189)
    # angle between span(z) and T for pad 8 and pad 10
    S0=Sys(cfg);jt=S0.jt
    for add in (8,10):
        worst=0.
        for (ty,l,n,p),js in S0.In.items():
            jx=S0.jx-10+add;a=np.arange(js[0],jx+1,2);f=np.arange(js[0],jt+1,2);G=gramT(ty,f,l,n,S0.Ff,S0.wf);i=len(js);m=len(a);U=np.hstack([np.eye(i),np.zeros((i,m-i))]);U[:,i:]=-np.linalg.solve(G[i:m,i:m],G[i:m,:i]).T;U=np.linalg.solve(np.linalg.cholesky(U@G[:m,:m]@U.T),U);g=U@G[:m,i:];worst=max(worst,np.linalg.eigvalsh(g@np.linalg.solve(G[i:,i:],g.T))[-1])
        eps=worst**.5;print('  pad',add,'cos of the angle between span z and T: %.3e -> kappa %.8f instead of .12'%(eps,.12/(1+eps)))
        if add==8: e8=eps
    final('data of program 1',.12,30.,o1);final('with kappa/(1+eps)',.12/(1+e8),30.,o1);final('beta 1.41',.12/(1+e8),30.,o1,arb('1.41'))
    # own strain check, additive form of the lemma
    T0=time.time();L,N,J=S0.Lw,S0.Nw,S0.Jw;d=max(J+2,6);fac=40;Mx,Mz,My=fac*L,fac*N,2*(fac*d//4);sig=(1-math.cos(math.pi*L/Mx))+(1-math.cos(math.pi*N/Mz))+(1-math.cos(math.pi*d/(2*My)));Sg=3.3;eta=Sg*sig/(2*(1-sig))+1e-8;nod=[(pi*k/My).cos() for k in range(My//2+1)];F=prof(J+1,nod);y=np.array([float(t.mid()) for t in nod]);V,D=fourier(S0.C,F,False,y);Va,Da=fourier(S0.C,F,True,y);P,R=np.arange(-L,L+1),np.arange(-N,N+1);G=[1j*al*P[:,None,None,None]*V,D,1j*ga*R[None,:,None,None]*V];ea=gam(1500)*4*max(((al*abs(P))[:,None,None,None]*Va).sum((0,1)).max(),Da.sum((0,1)).max(),((ga*abs(R))[None,:,None,None]*Va).sum((0,1)).max())
    ex=np.exp(2j*np.pi*np.outer(np.arange(Mx//2),P)/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),R)/Mz);lo,hi=9.,0.;ok=ea<1e-9;mn=9.
    for q in range(len(y)):
        s=fl(sum(arb(float(c))*nod[q]**(2*i) for i,c in enumerate(cfg['s'])));g=[[(ex@G[i][:,:,k,q]@ez.T).real for k in range(3)] for i in range(3)]
        for sg,sh in ((1.,s-eta),(-1.,Sg-1e-8-s)):
            m=lambda i,k:.5*sg*(g[i][k]+g[k][i])+(sh if i==k else 0.);a,b,c,p,r,t=m(0,0),m(1,1),m(2,2),m(0,1),m(0,2),m(1,2);w=min(a.min(),(a*b-p*p).min(),(a*(b*c-t*t)-p*(p*c-t*r)+r*(p*t-b*r)).min());ok&=bool(w>1e-9);mn=min(mn,w) if sg>0 else mn
    sm=max(float((sum(arb(float(c))*arb((2*k+1)/8000.,1/8000.)**(2*i) for i,c in enumerate(cfg['s']))).upper()) for k in range(4000));ok&=sm<=cfg['smax']
    e30=3.3*3*(1-math.cos(math.pi/30));print('  additive lemma at the grid of program 1 (30 points per degree) needs eta %.5f'%(e30/(2*(1-e30/3.3))));print('RESULT strain',('OK' if ok else 'FAIL'),'grid',Mx//2,Mz,len(y),'eta %.5f smallest minor %.2e float error %.1e sup s %.4f %.0fs %.0fMB'%(eta,mn,ea,sm,time.time()-T0,mem()))
