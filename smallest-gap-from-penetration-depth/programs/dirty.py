# uniform gap D=1 with nonmagnetic scatterers of rate g: closed weight k(E) against the Matsubara sum; exponents; sizes of what can fake a low exponent
import sys,numpy as np
sys.path.insert(0,__file__.rsplit('/',1)[0]); from bounds import Yn,inv,n,zt
v=np.linspace(0,14,28001); dv=v[1]-v[0]; u=np.linspace(0,1,8001)
def R(g): f=1/(np.cosh(v)*(np.cosh(v)+g)); return dv*(f.sum()-f[0]/2)
def k(kap,g):   # kap = sqrt(E^2-1); J(E) = int_kap^inf dq /(sqrt(1+q^2)(q^2+g^2)) ; q = kap + tan-type map
    th=np.arctan(kap/g)[...,None]; w=th+(np.pi/2-th)*u; q=g*np.tan(np.minimum(w,np.pi/2-1e-12)); f=1/np.sqrt(1+q*q)/g
    h=(np.pi/2-th[...,0])/(u.size-1); return 1+h*(f.sum(-1)-(f[...,0]+f[...,-1])/2)/R(g)
if __name__=='__main__':
    print('g: k at the edge, smallest k; s(T) weight form / Matsubara at T=.15,.3,.6; lowest n(T)-n_sheet, n(T)-n_any on x=1/T in .6..30')
    for g in (.03,.1,.3,1,3,10,100):
        z=np.linspace(0,6.5,701); E=1+z**2; kk=np.concatenate([k(c,g) for c in np.array_split(np.sqrt(E*E-1),20)]); dE=2*z*(z[1]-z[0]); dE[0]=0
        def s(T,more=False):
            e=1+np.linspace(0,1,701)**2*np.minimum(42.25,40*T); zz=np.sqrt(e-1); K=np.interp(zz,z,kk); w=2*zz*(zz[1]-zz[0])*K/(2*T)/np.cosh(np.minimum(e/2/T,300))**2
            return w.sum(),(w*(e/T*np.tanh(e/2/T))).sum()/w.sum()-1
        o=[]
        for T in (.15,.3,.6):
            om=lambda t:(np.arange(int(3000/t))+.5)*2*np.pi*t; Q=lambda w:1/((1+w*w)*(np.sqrt(1+w*w)+g)); W=om(T).max()+np.pi*T; I=2*np.pi*T/27*Q((np.arange(27*int(3000/T))+.5)*2*np.pi*T/27).sum() if T>.5 else None
            m=2*np.pi*T*Q(om(T)).sum(); r0=R(g); tail=0.5/W**2; o.append('%.5f/%.5f'%(s(T)[0],1-(m+tail)/r0))
        X=np.geomspace(.6,30,60); ns=np.array([s(1/x)[1] for x in X]); print('%6.2f: %.3f %.4f;'%(g,kk[0],kk.min()),' '.join(o),'; %+.4f %+.4f'%((ns-np.array([n(x) for x in X])).min(),(ns-np.array([zt(x) for x in X])).min()))
    print('identity: dirty loss = mixture of clean losses with gaps sqrt(1+p), density c(p)/(1+p), c = (p^-1/2-(p+g^2)^-1/2)/(2g): share of the sum rule, s at T=.15,.3,.6, edge moved to .9 (control)')
    for g in (.03,.3,1,3,100):
        q=np.exp(np.linspace(-16,16,6001)); dq=np.log(q[1]/q[0])*q; P=q*q; c=(1/q-1/np.sqrt(P+g*g))/(2*g)*2*q*dq/(1+P); r=c.sum()/R(g); f=lambda T,a=1.:(c*np.concatenate([Yn(z)[0] for z in np.array_split(np.minimum(np.sqrt(a*a+P)/T,600),24)])).sum()/c.sum()
        print('  g=%.2f: %.6f; %.5f %.5f %.5f; %.5f'%(g,r,f(.15),f(.3),f(.6),f(.15,.9)))
    print('Landau: largest gap/T from n with f = 0, 1, 3, 10:',' | '.join('n=%.1f: '%a+' '.join('%.2f'%inv(lambda x:n(x)/(1+f*Yn(x)[0][0]),a) for f in (0,1,3,10)) for a in (1,1.5,2,3,4)))
    eta=lambda x:x*x*.5/np.cosh(x/2)**2/2/(np.log1p(np.exp(-x))+x/(np.exp(x)+1)); print('C/S -> lowest level/T:',' '.join('%.1f: %.2f'%(a,inv(eta,a,1e-3)) for a in (1.5,2,2.5,3,4,5)))
    kB,mu,ph=1.380649e-23,4e-7*np.pi,2.067833848e-15
    for nm,Tc,lam,s1 in (('La',7.6,1.35e-6,.018),('Pr',10.1,1.3e-6,.0156),('Nd',11.1,.75e-6,.003)):
        J=ph**2*7e-9/(4*np.pi**2*mu*lam**2*kB); print(nm,'film 7 nm: stiffness J = %.1f K; classical phase loss T/4J at .1 Tc = %.4f, measured loss %.4f'%(J,.1*Tc/4/J,s1))
    x,wg=np.polynomial.hermite_e.hermegauss(80); wg/=wg.sum()
    for g0 in (1.76,1.0):
        for T in (.05,.1,.2):
            o=[]
            for sg in (.03,.05,.07,.1,.15,.2):
                q=np.clip(1+sg*x,.02,None); f=lambda T:(wg*q*Yn(g0*q/T)[0]).sum(); o.append('%.2f:%.2f'%(sg,inv(n,np.log(f(T*1.01)/f(T/1.01))/(2*np.log(1.01)))*T/g0))
            print('gap %.2f Tc, T = %.2f Tc: spread of Tc -> ceiling/true gap'%(g0,T),' '.join(o))
