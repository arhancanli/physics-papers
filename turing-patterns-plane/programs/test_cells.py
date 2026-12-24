# floating-point test, raw values of the Lyapunov form at random xi inside cells, on a LARGER finite set of modes than the certificate uses (no tail estimate), and tail/Lam check.  usage: test_cells.py DATA.npz
import sys,os,numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import stab; from stab import *
o=Data(sys.argv[1]); g=np.random.default_rng(3); k=o.k; nc=1 if o.lat else 2
cells=[(.4966,.27,.015),(.3,.1,.02),(.12,.05,.01),(.05,.02,.003),(.011,.003,.0004),(.49,.01,.02)]
for x,y,r in cells:
    KB,KT=(20,62) if o.lat else choose(np.hypot(x,y)*k)
    res=form(o,(x*k,y*k),r*k*np.sqrt(2)*(1+1e-12),[(a*r*k,b*r*k) for a in (-1,1) for b in (-1,1)],KB,KT,1e-6,crit=nc if np.hypot(x,y)<.33 or not o.lat else 0,theta0=6.,full=True)
    N=res['N']; n=len(N); KK=34 if o.lat else 17; E=modes(KK); m=len(E); assert (E[:n]==N).all(); P=np.diag(np.r_[np.ones(m),np.full(m,s*s/sig)]); ii=np.r_[np.arange(n),m+np.arange(n)]; P[np.ix_(ii,ii)]=res['P']; M=o.M(E,E,True); ex,ey=cart(E,k); lo=1e9; gr=-1e9
    for t in range(4):
        dx,dy=(g.random(2)*2-1)*r*k if t else (r*k,r*k); q=(ex+x*k+dx)**2+(ey+y*k+dy)**2; L=M-np.diag(np.r_[q,D*q]); w=1/np.sqrt(np.r_[q+1,s*s*d*(q+1)]); F=-(P@L); F=(F+F.T)/2*np.outer(w,w); lo=min(lo,np.linalg.eigvalsh(F)[0]); 
        if m<900: gr=max(gr,np.linalg.eigvals(L).real.max())
    print('cell (%.4f,%.4f) r %.4f certificate %s err %.1e; modes %d in form, %d here: smallest relative value %.1e, min eig P_N %.3f%s'%(x,y,r,res['ok'],res.get('err',0),n,m,lo,np.linalg.eigvalsh(res['P'])[0],', largest real part of an eigenvalue %.5f'%gr if m<900 else ''),flush=True)
print('Lam %.3f grid %.3f'%(o.Lam,o.lamgrid))
