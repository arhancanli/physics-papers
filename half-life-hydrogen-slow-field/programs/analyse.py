# Reads logs/runs.log; computes the static width of the two one-dimensional atoms (smooth exterior complex scaling) and the statistics quoted in Section 13.
# Floating point, no part of the proofs. Writes reference.json (argument 1: folder for it) for figure.py.
import numpy as np, sys, re, json, os
from scipy.linalg import solve_banded
here=os.path.dirname(os.path.abspath(__file__)); out=sys.argv[1] if len(sys.argv)>1 else here+'/logs'
def width(pot,F,dx,th=.25):   # -2 Im E of the resonance near -1/2
    L=40+3/F; n=int(L/dx); x=np.arange(-n,n+1)*dx; s=np.sign(x)*np.maximum(abs(x)-.45/F,0); r=np.sqrt(s*s+4); G=np.sign(x)*(r-2); Gp=abs(s)/r
    y=x+1j*np.tan(th)*G; J=1+1j*np.tan(th)*Gp; q=np.exp(-2*abs(x)/.8-2j*np.sign(x)*y.imag/.8); W=(-1/np.sqrt(y*y+2) if pot==0 else -4.5*q/(1+q)**2)-F*y
    Jh=.5*(J[1:]+J[:-1]); up=np.zeros(len(x),complex); dn=up.copy(); up[:-1]=-.5/(J[:-1]*Jh*dx*dx); dn[1:]=-.5/(J[1:]*Jh*dx*dx); d=W-up-dn; d[0]=W[0]+1/(J[0]**2*dx*dx); d[-1]=W[-1]+1/(J[-1]**2*dx*dx)
    E=-.5-2.5*F*F+0j; v=np.exp(-abs(x)).astype(complex); ab=np.zeros((3,len(x)),complex); ab[0,1:]=up[:-1]; ab[2,:-1]=dn[1:]
    for it in range(14):
        ab[1]=d-E-1e-13; w=solve_banded((1,1),ab,v); v=w/np.sqrt((w*w*J).sum())
        if it>1: Hv=d*v; Hv[:-1]+=up[:-1]*v[1:]; Hv[1:]+=dn[1:]*v[:-1]; E=(v*Hv*J).sum()/(v*v*J).sum()
    return -2*E.imag
wid=lambda pot,F:np.exp((4*np.log(width(pot,F,.03))-np.log(width(pot,F,.06)))/3)
def mean(pot,F,m=20):   # static width averaged over a half cycle
    x,w=np.polynomial.legendre.leggauss(m); ph=1.25*(x+1)/2; w=w*1.25/2; return sum(2*b*wid(pot,F*np.cos(a)) for a,b in zip(ph,w) if 2/3/(F*np.cos(a))-2/3/F<14)/np.pi
g=lambda y:1.5/y*((1+.5/y**2)*np.arcsinh(y)-np.sqrt(1+y*y)/2/y)
a=np.array([[float(q) for q in m.groups()] for m in (re.match(r'RESULT pot (\d) F (\S+) Z \S+ gamma (\S+) E0 \S+ lossHC (\S+) A (\S+) B (\S+)',l) for l in open(here+'/logs/runs.log')) if m])
ref={}; print('runs in the log:',len(a))
for pot in (1,0):
    for F in sorted(set(a[a[:,0]==pot][:,1]),reverse=True):
        s=a[(a[:,0]==pot)&(a[:,1]==F)&(a[:,3]>0)]; M=mean(pot,F); ref['%d %.3f'%(pot,F)]=M; y=s[:,2]; rate=s[:,3]*y*F/np.pi; Rr=rate/(M*np.exp(2/3*(1-g(y))/F)); bad=(abs(s[:,4]-s[:,5])/s[:,3]>.3).sum()
        print('%s F %.3f runs %3d | F ln(rate): min %.3f median %.3f max %.3f | static mean %.3f | rate/reference: min %.2f 10%% %.2f median %.2f 90%% %.2f max %.2f | F|ln of it| <= %.3f | two time windows differ by > 30%%: %d'%('one level   ' if pot else 'soft Coulomb',F,len(s),*[F*np.log(q) for q in (rate.min(),np.median(rate),rate.max(),M)],Rr.min(),np.quantile(Rr,.1),np.median(Rr),np.quantile(Rr,.9),Rr.max(),abs(F*np.log(Rr)).max(),bad))
s=a[(a[:,0]==0)&(a[:,1]==.025)&(a[:,2]>.92995)&(a[:,2]<.99005)]; s=s[np.argsort(s[:,2])]; med=np.array([np.median(s[max(0,i-10):i+11,3]) for i in range(len(s))]); k=np.argsort(s[:,3]/med)[::-1][:4]
print('soft Coulomb, F 0.025, omega/F 0.93 to 0.99: largest rate / local median',[(round(s[i,2],4),round(s[i,3]/med[i],2)) for i in k])
json.dump(ref,open(out+'/reference.json','w'),indent=1); print('RESULT analyse DONE')
