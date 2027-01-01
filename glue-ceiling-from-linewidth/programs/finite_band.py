# Bands of finite width at their own transition temperature (T = 1): density of states = sum of boxes (height c, half width D), boson weights a at energies O, all k alike,
# self-consistent normal state on the imaginary and on the real axis (with the real part of Sigma). The coupling is tuned so that T is exactly the transition temperature.
# Columns: rise Gamma(max)-Gamma(0), to be compared with 13.59 (rule of versions 1 and 2); r of the sharper test of versions 1 and 2; kappa = ratio of the largest density of final
# states to the smallest within |w| <= E; new rule: what the occupied side has and what it needs; V = new sharper test with kappa only; V' = with the density known to 5 per cent.
# max S: largest S(n) of Theorem 1 with one fixed weight p (must be >= 1); then the differences between the two axes in sigma (relative) and in S.
# Every superconductor must have new rule "has >= needs", V >= 1 and V' >= 1. Controls: 0.6 of the coupling (no superconductor) must give V' < 1; pairing 1.3 times the damping must give V' < 1.
import numpy as np, sys, os, time, resource
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from bandrule import Kn,pfun,test,box as kbox,LP,refine,need,grid
PI=np.pi; N=200; n=np.arange(N); w=(2*n+1)*PI
def lam(a,O):
    j=np.arange(2*N+1); l=(a[:,None]*2*O[:,None]/(O[:,None]**2+(2*PI*j)**2)).sum(0); return l[abs(n[:,None]-n[None])],l[n[:,None]+n[None]+1]
def matsubara(A,l1,l2,box):        # normal state; returns sigma(n), band factor, largest pairing eigenvalue
    s=np.zeros(N)
    for _ in range(500):
        v=sum(c*2/PI*np.arctan(D/(w+s)) for c,D in box); t=PI*A*(l1-l2)@v
        if abs(t-s).max()<1e-10*(1+abs(t).max()): break
        s=.4*s+.6*t
    d=np.sqrt(v/(w+s)); return s,v,np.linalg.eigvalsh(PI*A*d[:,None]*(l1+l2)*d)[-1]
def critical(a,O,box,share=1.):
    l1,l2=lam(a,O); lo,hi=0.,.5
    while matsubara(hi,l1,l2,box)[2]*share<1:
        lo=hi; hi*=1.7
        if hi>1e5: return None
    for _ in range(36):
        c=(lo+hi)/2; lo,hi=(c,hi) if matsubara(c,l1,l2,box)[2]*share<1 else (lo,c)
    return hi,*matsubara(hi,l1,l2,box)[:2]
def width(a,O,box,P=1000):         # Gamma(w) and the density of final states rho(e) on the real axis, with the real part of Sigma (Kramers-Kronig of a piecewise linear function)
    Dm=max(D for c,D in box if D<1e5); X=4*O.max()+2*Dm+60; u=np.linspace(-1,1,P+1); x=X*np.sinh(3.2*u)/np.sinh(3.2); h=np.diff(x); q=lambda y:y*np.log(np.abs(np.where(y==0,1,y))); Q=q(x[:,None]-x[None]); T=np.zeros((P+1,P+1))
    T[:,1:-1]=Q[:,:-2]/h[None,:-1]-Q[:,1:-1]*(1/h[:-1]+1/h[1:])[None]+Q[:,2:]/h[None,1:]; T/=PI; G=np.ones(P+1); f=lambda y:1/(1+np.exp(np.clip(y,-500,500)))
    for it in range(600):
        z=x-T@G; g=np.maximum(G,1e-10); r=sum(c*(np.arctan((D-z)/g)+np.arctan((D+z)/g))/PI for c,D in box); I=lambda y:np.interp(y,x,r,0,0)
        t=sum(PI*A*((1/np.expm1(o)+f(o-x))*I(x-o)+(1/np.expm1(o)+f(o+x))*I(x+o)) for A,o in zip(a,O))
        if abs(t-G).max()<1e-7*t.max(): break
        G=.5*G+.5*t
    return x,G,r
def sig(x,G): return np.array([np.trapezoid(G*y/(y*y+x*x),x) for y in w])/PI
def step5(s):                      # the sharper test of versions 1 and 2
    K=100; l=np.zeros(2*K+2); l[1:]=np.diff(s)[:2*K+1]/(2*PI) if len(s)>2*K+1 else np.r_[np.diff(s),np.zeros(2*K+2-len(s))]/(2*PI); i=np.arange(K); q=l[abs(i[:,None]-i[None])]+l[i[:,None]+i[None]+1]; q[i,i]=l[2*i+1]-2*np.cumsum(l)[:K]; d=1/np.sqrt(2*i+1.); return np.linalg.eigvalsh(d[:,None]*q*d)[-1]
def one(o): return np.array([1.]),np.array([o])
def broad(Oc,pw,k=12): O=np.geomspace(1.,Oc,k); return O**pw*np.gradient(O),O
def soft(Oc,k=9): O=np.geomspace(.3,Oc,k); return np.gradient(O)/O,O            # a(O) ~ 1/O from 0.3: large width at the Fermi level
def state(a,O,box,share=1.,fac=1.): A,s,v=critical(a,O,box,share); x,G,r=width(A*fac*a,O,box); S,d=schur(a,O,A,v,x,r); return x,G,r,s,S,d
def schur(a,O,A,v,x,r,t=(1.1,20.,.45)):      # S(n) of Theorem 1 from the imaginary axis, and from the density of final states by (S = int int D K_n): largest value, largest difference
    l1,l2=lam(a,O); p=pfun(t,N); q=p[None]/p[:,None]; S1=PI*A*((l1*(q-1)+l2*(q+1))*v).sum(1)/w; S2=(A*a[None]*np.trapezoid(Kn(range(6),O,x,t,N)*r,x,axis=2)).sum(1); return S1.max(),abs(S1[:6]-S2).max()
def Vp(x,G,r,E): q=lambda e:np.interp(e,x,r,0,0); return test(x,G,E,lambda e:q(e)/1.05,lambda e:q(e)*1.05,n=12)[0]
MODELS=[('flat 80, boson 7.5',one(7.5),[(1,80)]),('flat 20, boson 3',one(3.),[(1,20)]),('peak 4 in 60, boson 7.5',one(7.5),[(.5,60),(.5,4)]),('flat 80, soft bosons to 20',soft(20),[(1,80)]),('flat 80, bosons to 80',broad(80,-.5),[(1,80)]),('flat 40, bosons to 40',broad(40,-.5),[(1,40)]),('flat 20, bosons to 20',broad(20,-.5),[(1,20)]),('flat 3, bosons to 80',broad(80,-.5),[(1,3)])]
if __name__=='__main__':
    t0=time.time(); ok=True; print('%-26s %6s %6s %6s | %5s %5s %6s %6s | %6s %6s | max S, two axes: sigma, S'%('half width, boson energy','max','rise','old r','E','kappa','has','needs','V',"V'"))
    for name,(a,O),b in MODELS:
        x,G,r,s,S,dS=state(a,O,b); E=max(15.,O.max()+6); ins=abs(x)<=E; kap=r.max()/r[ins].min(); G0=np.interp(0,x,G); ax=abs(sig(x,G)-s)[:10].max()/s[:10].max(); line='%-26s %6.2f %6.2f %6.3f | %5.0f '%(name,G.max(),G.max()-G0,step5(s),E); v2=Vp(x,G,r,E); ok&=v2>=1
        if kap<30:
            lo,hi=kbox(E,kap); L=LP(E,lo,hi,1,.9/kap); t,z=L.best(n=14); V0,g=refine(L,lo,hi,t); f=need(dict(E=E,side=1,theta=.9/kap,p=t,kn=list(L.kn),g=list(g)),lo,hi,grid(E))[0]; C=1/(V0*max(1,f)); has=G[ins&(x<=0)].max()-.9*G0/kap; V=test(x,G,E,lo,hi,n=14)[0]; ok&=has>=C and V>=1; line+='%5.2f %6.2f %6.2f | %6.3f'%(kap,has,C,V)
        else: line+='%5s %6s %6s | %6s'%(('-',)*4)
        ok&=S>=1 and dS<.01; print(line+' %6.3f | %.3f  %.0e %.0e'%(v2,S,ax,dS),flush=True)
    c=[]
    for name,(a,O),b in (MODELS[0],MODELS[6]):
        for lab,k in (('0.6 of the coupling',dict(fac=.6)),('pairing 1.3 times the damping',dict(share=1.3))): x,G,r,s=state(a,O,b,**k)[:4]; c.append(Vp(x,G,r,max(15.,O.max()+6))); print("control %-26s %-30s V' = %.3f"%(name,lab,c[-1]),flush=True)
    ok&=max(c)<1; print('finite_band:','PASS' if ok else 'FAIL','%s'%''); sys.stderr.write('%.0f s, peak MB %.0f\n'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3))); sys.exit(not ok)
