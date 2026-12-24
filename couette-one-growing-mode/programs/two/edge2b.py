"""PROGRAM 2, second part: residuals of phi, psi on a physical grid, sup norms on a grid, final statement in mpmath intervals."""
from edge2 import *
import prog2b
from prog2b import functional,Dual,vnorm,sup,ptab,trig
def supg(F,fac=16):
    """sup |F|: for the unit vector e at the maximum, e.F is a trigonometric polynomial in x, z, arccos y; second derivative <= deg^2 sup, so grid value >= sup(1-sum (deg d)^2/2)"""
    L,N,J=F.dims();d=J+2;Mx,Mz,My=fac*max(L,1),fac*max(N,1),2*(fac*d//2);ys=[mp.cos(mp.pi*k/My) for k in range(My//2+1)];T=ptab(J+1,ys);V=F.arrays(T,False,False)[0];ea=GA*4*F.arrays(T,True,False)[0].sum((1,2,3,4)).max()+1e-12;X=trig(L,Mx,Mx);Z=trig(N,Mz,Mz);b=0.
    for q in range(len(ys)):
        s=0.
        for i in range(3):
            g=np.zeros((Mx,Mz))
            for tx in (0,1):
                for tz in (0,1):
                    A=V[i,:,:,tx,tz,q]
                    if A.any(): g+=X[tx]@A@Z[tz].T
            s=s+g*g
        b=max(b,float(s.max()))
    return (math.sqrt(b)+3*ea)/(1-((L*math.pi/Mx)**2+(N*math.pi/Mz)**2+(d*math.pi/(2*My))**2)/2*(1+1e-9))*ST
def data2(cfg):
    Re,F=read(cfg['sol']);_,hi=cutfield(F,*cfg['cut']);fi,ps=read(cfg['eig'],(1,2));m0=cfg['mu0'];Jm=F.dims()[2]+max(fi.dims()[2],ps.dims()[2])+10;Yt=Y(Jm+6,2*(Jm+12));o={};A=Func(fi,Yt);g0=g1=0.
    for k,(js,x) in pick(ps).items(): W=x[None];g0+=float(A(k,js,W)[0]);g1+=float(A(k,js,W,True)[0])*GA*ST
    o['Gamma']=[g0,g1]
    for nm,V,U,pr in (('phi',fi,pick(ps),[(1.,0,F,True,fi,False),(1.,0,fi,False,F,True)]),('psi',ps,pick(fi),[(-1.,0,F,True,ps,False),(1.,1,ps,False,F,True)])):
        d=Dual(Jm);H=Func(V,Yt);p=pe=0.
        for k,js,g,ga in functional(V,pr,Re):
            E=np.eye(len(js));g=g-m0*H(k,js,E);ga=ga+abs(m0)*H(k,js,E,True);d.add(k,js,g,ga)
            if k in U: x=np.zeros(len(js));x[(U[k][0]-js[0])//2]=U[k][1];p+=x@g;pe+=GA*ST*(abs(x)@ga)
        o['res_'+nm]=d.val();o['pair_'+nm]=[p,pe];say('  P2 %s: residual <= %.3e (rounding %.1e), pair %.2e +- %.1e, %.0fs mem %.0f'%(nm,d.val(),math.sqrt(d.b),p,pe,time.time()-T0,mem()))
    d=Dual(Jm)
    for k,js,g,ga in functional(Field(),[(1.,1,ps,False,fi,False),(-1.,0,fi,False,ps,False)],Re): d.add(k,js,g,ga)
    o.update(f=d.val(),nphi=vnorm(fi)*ST,npsi=vnorm(ps)*ST,sphi=supg(fi),spsi=supg(ps),w=sup(hi));json.dump(o,open(cfg['out']+'_data2.json','w'));say('RESULT P2 data OK: (phi,psi) %.10f +- %.1e, |f| <= %.4f, |phi| %.6f |psi| %.6f sup|phi| <= %.4f sup|psi| <= %.4f sup|u_h-u_l| <= %.3e, %.0fs mem %.0f'%(g0,g1,o['f'],o['nphi'],o['npsi'],o['sphi'],o['spsi'],o['w'],time.time()-T0,mem()))
def final2(cfg):
    iv=mp.iv;iv.prec=120;o=json.load(open(cfg['out']+'_data2.json'));E=lambda v:iv.mpf(float(v));I=lambda v:iv.mpf([0,mp.mpf(float(v))*(1+mp.mpf(10)**-9)]);Re=E(read(cfg['sol'])[0]);ka,et,th,de,m0=[E(cfg[k]) for k in ('kappa','eta','theta','delta','mu0')];r=I(cfg['r']);c=4/iv.pi*Re
    p=c*I(o['w'])+2*Re*I(cfg['beta'])*r;t=2*iv.sqrt(ka*et)-p.b;Ga=iv.mpf([mp.mpf(o['Gamma'][0])-mp.mpf(o['Gamma'][1]),mp.mpf(o['Gamma'][0])+mp.mpf(o['Gamma'][1])]);Nz=m0+th*Ga-de;q=I(max(abs(o['pair_'+k][0])+o['pair_'+k][1] for k in ('phi','psi')));r1=I(o['res_phi'])+c*r*I(o['sphi']);r2=I(o['res_psi'])+c*r*I(o['spsi'])
    if not(t.a>0 and Nz.a>0): say('RESULT P2 final FAIL: t or N not positive');return False
    e=abs(th)*(q+r*I(o['f'])+r1*r2/t.a)/Nz.a;ok=bool(m0.b<0) and bool(e.b<-m0.b);f=lambda v:mp.nstr(mp.mpf(v),6);say('  P2 p <= %s, t >= %s, residuals <= %s %s, N >= %s'%tuple(map(f,(p.b,t.a,r1.b,r2.b,Nz.a))));say('RESULT P2 final %s: exactly one zero mu in Re mu <= delta, |mu - (%s)| <= %s; growth rate %s +- %s; the others < %s'%('OK' if ok else 'FAIL',f(m0.mid),f(e.b),f((-m0/Re).mid),f((e/Re).b),f((-de/Re).b)));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'data':data2,'final':final2,'strain':prog2b.strain}[sys.argv[1]](cfg)
