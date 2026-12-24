"""PROGRAM 1, second part: residuals of the stored growing mode phi and adjoint mode psi, and the final statement (Arb)."""
from cone1 import *
import prog1b
from prog1b import functional,DN,norm,supfield
def supgrid(C,fac=16):
    """sup |f| of a stored field: e.f (e = direction at the maximum) is a trigonometric polynomial of degree L, N, d in x, z, arccos y; one move at distance s loses at most (1-cos(deg s)) sup"""
    L,N,J=dims(C);d=J+2;Mx,Mz,My=fac*max(L,1),fac*max(N,1),2*(fac*d//2);ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];T=prog1b.pts(J,ys);F,_=fourier(C,T,None,False);Fa,_=fourier(C,T,None,True);ex=np.exp(2j*np.pi*np.outer(np.arange(Mx),np.arange(-L,L+1))/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),np.arange(-N,N+1))/Mz);b=0.
    for q in range(len(ys)): b=max(b,float(sum((ex@F[:,:,i,q]@ez.T).real**2 for i in range(3)).max()))
    ea=gam(DEPTH)*4*Fa.sum((0,1)).max()+1e-12;return (math.sqrt(b)+2*ea)/(1-(1-math.cos(math.pi*L/Mx))-(1-math.cos(math.pi*N/Mz))-(1-math.cos(math.pi*d/(2*My))))*UP
def data(cfg):
    Re,C=loadsol(cfg['sol']);lo,hi=trunc(C,*cfg['cut']);phi,psi=modes(cfg['eig']);m0=float(cfg['mu0']);out={};G=0.;Ge=0.;A=L2Dual(phi)
    for k,(m,x) in psi.items():
        if k in A.d: a,g,ga_=A.d[k];z=np.zeros(int(max(a.max(),m.max()))+1);z[m]=x;G+=z[a]@g;Ge+=gam(DEPTH)*UP*(abs(z[a])@ga_)
    out['Gamma']=(G,Ge)
    for nm,V,W,terms in (('phi',phi,psi,[(1.,0,C,phi,True,False),(1.,0,phi,C,False,True)]),('psi',psi,phi,[(-1.,0,C,psi,True,False),(1.,1,psi,C,False,True)])):
        d=DN(0);P=0.;Pe=0.;F=L2Dual(V)
        for kk,m,g,ga_ in functional(V,terms,Re,0):
            h=F.on(kk,m,np.eye(len(m)));ha=F.on(kk,m,np.eye(len(m)),True);g=g-m0*h;ga_=ga_+abs(m0)*ha;d.add(kk,m,g,ga_)
            if kk in W: x=np.zeros(len(m));x[(W[kk][0]-m[0])//2]=W[kk][1];P+=x@g;Pe+=gam(DEPTH)*UP*(abs(x)@ga_)
        out['res_'+nm]=d.val();out['pair_'+nm]=(P,Pe);pr('  %s: dual norm of the residual <= %.3e (rounding %.1e), paired with the other mode %.2e +- %.1e  %.0fs mem %.0f'%(nm,d.val(),math.sqrt(d.e),P,Pe,time.time()-T0,mem()))
    d=DN(0)
    for kk,m,g,ga_ in functional({},[(1.,1,psi,phi,False,False),(-1.,0,phi,psi,False,False)],Re,0): d.add(kk,m,g,ga_)
    out['f']=d.val();out.update(nphi=norm(phi)*UP,npsi=norm(psi)*UP,sphi=supgrid(phi),spsi=supgrid(psi),w=supfield(hi));json.dump(out,open(cfg['out']+'_data1.json','w'))
    pr('RESULT data OK: (phi,psi) %.10f +- %.1e, |f| <= %.4f, |phi| %.6f |psi| %.6f sup|phi| <= %.4f sup|psi| <= %.4f sup|u_h-u_l| <= %.3e  %.0fs mem %.0f'%(G,Ge,out['f'],out['nphi'],out['npsi'],out['sphi'],out['spsi'],out['w'],time.time()-T0,mem()))
def final(cfg):
    Re=loadsol(cfg['sol'])[0];o=json.load(open(cfg['out']+'_data1.json'));pi=arb.pi();X=lambda v:arb(float(v));up=lambda v:X(v)*(1+arb(0,1e-12));r,beta=up(cfg['r']),up(cfg['beta']);Re=arb(Re);kap,eta,th,de,m0=[X(cfg[k]) for k in ('kappa','eta','theta','delta','mu0')]
    p1=4/pi*Re*up(o['w']);p2=2*beta*r*Re;p=p1+p2;t=2*(kap*eta).sqrt()-p;Ga=X(o['Gamma'][0])+arb(0,o['Gamma'][1]);pair=max(abs(o['pair_phi'][0])+o['pair_phi'][1],0.);r1=up(o['res_phi'])+4/pi*Re*r*up(o['sphi']);r2=up(o['res_psi'])+4/pi*Re*r*up(o['spsi']);Nz=m0+th*Ga-de
    e=abs(th)*(up(pair)+r*up(o['f'])+r1*r2/t)/Nz;ok=bool(t>0) and bool(Nz>0) and bool(m0<0) and bool(e<abs(m0)) and bool(e<abs(m0)+de);s=lambda v:v.str(6,radius=False)
    pr('  p = %s (cut) + %s (true flow) = %s ; t = 2 sqrt(kappa eta) - p = %s ; mu0+theta Gamma-delta %s'%tuple(map(s,(p1,p2,p,t,Nz))));pr('  residual norms with the true flow %s %s ; three parts of theta e: pair %s flow %s product %s'%tuple(map(s,(r1,r2,abs(th)*up(pair)/Nz,abs(th)*r*up(o['f'])/Nz,abs(th)*r1*r2/t/Nz))))
    pr('RESULT final %s: one zero, mu within %s of %s ; growth rate %s +- %s ; all other growth rates have real part < %s'%('OK' if ok else 'FAIL',s(e),s(m0),s(-m0/Re),s(e/Re),s(-de/Re)));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'data':data,'final':final,'strain':prog1b.verify_strain}[sys.argv[1]](cfg)
