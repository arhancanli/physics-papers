# What the rule and the sharper test give for a band of finite width (assumption E2 violated): one flat, symmetric band of half width W, one boson
# energy, coupling tuned so that T is exactly the T_c of this band (self-consistent self-energy at Matsubara energies and at real energies).
# The sharper test (recipe, step 5) is then applied (a) to the full curve of the width, which falls at the band edge, (b) to the curve up to E = W/2,
# continued as a constant. Energies in units of k T. Floating point. Control: the infinitely wide band must give r = 1 and the rise of rule 1.
import numpy as np
from scipy.optimize import brentq
N=220; n=np.arange(-N,N); om=np.pi*(2*n+1); s=np.sign(om); IX=abs(n[:,None]-n[None])
def normal(lam,W):
    L=lam[IX]; x=om.copy()
    for _ in range(400):
        w=(2/np.pi)*np.arctan(W/abs(x)) if np.isfinite(W) else np.ones_like(x); y=om+np.pi*(L@(s*w))
        if abs(y-x).max()<1e-12: break
        x=.5*(x+y)
    return x,w,L
def top(lam,W):
    x,w,L=normal(lam,W); d=np.sqrt(w/abs(x)); return np.linalg.eigvalsh(np.pi*L*d[:,None]*d[None])[-1]
def rtest(sig):
    K0=len(sig); M=K0//2; l=np.zeros(2*K0+2); l[1:K0]=np.diff(sig)/(2*np.pi); m=np.arange(M); K=l[abs(m[:,None]-m[None])]+l[m[:,None]+m[None]+1]
    K[m,m]=l[2*m+1]-2*np.concatenate([[0],np.cumsum(l[1:M])]); d=1/np.sqrt(2*m+1.); return np.linalg.eigvalsh(K*d[:,None]*d[None])[-1]
def width(A,Om,W):
    B=3*W if np.isfinite(W) else 240.; e=np.linspace(-B,B,8001); G=np.full_like(e,np.pi*A); b=1/np.expm1(Om); f=lambda y:1/(np.exp(np.clip(y,-500,500))+1)
    for _ in range(300):
        R=(np.arctan2(W-e,G)+np.arctan2(W+e,G))/np.pi if np.isfinite(W) else np.ones_like(e); out=0. if np.isfinite(W) else 1.
        r=lambda y:np.interp(y,e,R,left=out,right=out); g=np.pi*A*((b+f(Om-e))*r(e-Om)+(b+f(Om+e))*r(e+Om))
        if abs(g-G).max()<1e-9: break
        G=.5*(G+g)
    return e,G
def sigma_from(e,G,E):      # the curve up to E, continued as a constant: (1/pi) int w_m G/(w^2+w_m^2)
    k=abs(e)<=E; C=G[k][0]; w=om[n>=0][:160,None]; return (np.trapezoid((G[k]-C)*w/(e[k]**2+w*w),e[k],axis=1)/np.pi+C)
bad=0
for W in (np.inf,300.,80.,40.):
    for Om in (4.,7.49,15.):
        base=2*Om/(Om*Om+(2*np.pi*np.arange(2*N+1))**2); A=brentq(lambda a:top(a*base,W)-1,.5,60,xtol=1e-7); x,w,L=normal(A*base,W)
        full=rtest((x-om)[n>=0][:160]); e,G=width(A,Om,W); cut=rtest(sigma_from(e,G,W/2 if np.isfinite(W) else 200.)); rise=G[abs(e)<=(W/2 if np.isfinite(W) else 200.)].max()-np.interp(0,e,G)
        print('W %5s  boson %5.2f  rise of the half width %.2f  r from the full curve %.3f  r from the curve up to W/2, then constant %.3f'%(W,Om,rise,full,cut))
        bad+=(not np.isfinite(W) and (abs(full-1)>2e-3 or abs(cut-1)>4e-3)) or (W<=80 and not full<.8)
print('finite_band OK: wide band r = 1 (control); with W = 40 and 80 the full curve gives r below .8 at the true T_c' if not bad else 'finite_band FAILED')
raise SystemExit(bool(bad))
