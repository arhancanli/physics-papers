# The rule for a band of ANY shape (Theorem 2 of the paper). Units hbar = k_B = T = 1. numpy; scipy only for "make" and "test".
#   python3 bandrule.py                    checks the stored functions (certificates.json) on other grids, prints Table 1; controls that must fail
#   python3 bandrule.py make OUT.json      finds them again by linear programming (about three minutes)
#   python3 bandrule.py test CURVE.txt T E KAPPA   sharper test of measured curves: column 1 = w (energy from the Fermi level, occupied side negative), then one column Gamma (half width) for each k; T in the same units
# One process: boson energy O, final state energy e. Width: Gamma(w) = pi { [b(O)+f(-e)] at w = e+O, [b(O)+f(e)] at w = e-O }. Entry in the Schur test at w_n:
#   K_n(O,e) = (1/w_n) sum_m 2O/(O^2+(w_n-w_m)^2) |w_m|/(w_m^2+e^2) [p(m)/p(n) - sign(w_n w_m)].
# A certificate (p, g >= 0 on the window) is valid if for all n >= 0, all O <= E-5 and all densities D(e) with lo <= D <= hi
#   (A) int D(e) {int g dGamma_(O,e) - K_n(O,e)} de >= theta Gamma_(O,D)(0) int g,    and, for all O <= 3E/2,  (B) the same with K = 0.
# Table: lo = 1/kappa for |e| <= E and 0 outside, hi = 1, theta = 0.9/kappa, window [-E,0]. Free rule: every pair (O,e) with O+|e| <= E alone, theta = 0, window [-E,E].
import numpy as np, sys, json, os, time, resource
PI=np.pi; NS=(0,1,2,3,4,5,6,8,11,16,25,45,90); NC=[0,1,2,3,4,5,6,7,9,12,18,30,60,120,300]
def pfun(t,M): w=(2*np.arange(M)+1)*PI; return w**(-t[0])*(1+(w/t[1])**2)**(-t[2])
def Kn(ns,O,e,t,M=700):
    w=(2*np.arange(M)+1)*PI; m=np.arange(M); p=pfun(t,M); W=w[:,None]/(w[:,None]**2+e[None]**2); out=np.zeros((len(ns),len(O),len(e))); o=O[:,None]
    for i,n in enumerate(ns): q=p/p[n]; out[i]=((2*o/(o*o+(2*PI*(n-m))**2)*(q-1)+2*o/(o*o+(2*PI*(n+m+1))**2)*(q+1))@W)/w[n]
    return out
def cells(E,h0=.12,h1=.045,far=60.):      # midpoints and widths of cells; +-E are cell edges
    a=[0.]; c=[E]
    while a[-1]<E: a.append(a[-1]+h0+h1*a[-1])
    a=np.array(a)*E/a[-1]
    while c[-1]<far*E: c.append(c[-1]+h0+h1*(c[-1]-E)*1.6)
    x=np.concatenate([a,c[1:]]); x=np.concatenate([-x[:0:-1],x]); return (x[1:]+x[:-1])/2,np.diff(x)
fe=lambda x:1/(1+np.exp(np.clip(x,-700,700)))
def box(E,kap): return (lambda e:np.where(np.abs(e)<=E,1/kap,0.)),(lambda e:np.ones_like(e))
def hat(x,kn,side):
    a=np.abs(x); i=np.clip(np.searchsorted(kn,a)-1,0,len(kn)-2); u=(a-kn[i])/(kn[i+1]-kn[i]); ok=(a<=kn[-1])&((side==2)|(x<=0)); H=np.zeros(x.shape+(len(kn),)); J=np.nonzero(ok)
    H[J+(i[J],)]=1-u[J]; H[J+(i[J]+1,)]+=u[J]; return H
def knots(E): return np.concatenate([np.linspace(0,8,11),8+(E-8)*(np.linspace(0,1,27)[1:])**1.4])
def weights(kn,side): d=np.diff(kn); c=np.zeros(len(kn)); c[:-1]+=d/2; c[1:]+=d/2; return c*side
def cost(c): return float(weights(np.array(c['kn']),c['side'])@np.array(c['g']))
def gfun(c,x): return np.where((np.abs(x)<=c['E'])&((c['side']==2)|(x<=0)),np.interp(np.abs(x),c['kn'],c['g']),0.)
def spread(c,O,e): b=1/np.expm1(O); return PI*np.stack([gfun(c,e+o)*(b[j]+fe(-e))+gfun(c,e-o)*(b[j]+fe(e)) for j,o in enumerate(O)])
def subtr(O,th,hi): return th*PI*(1/np.expm1(O)+fe(O))*(hi(O)+hi(-O))
class LP:
    def __init__(s,E,lo,hi,side,theta,nO=40,h0=.12,h1=.045,more=()):
        s.E,s.side,s.theta=E,side,theta; s.e,s.de=cells(E,h0,h1); k=nO//5; s.O=np.concatenate([np.geomspace(.1,2.4,k),np.geomspace(2.8,E-5,nO-k),more]); s.OX=np.geomspace(.05,1.5*E,nO//2); s.kn=knots(E); s.c=weights(s.kn,side); s.lo,s.hi=lo(s.e),hi(s.e)
        s.A=s.rows(s.O); s.AX=s.rows(s.OX); s.sb=subtr(s.O,theta,hi); s.sx=subtr(s.OX,theta,hi); s.cut=[]
    def rows(s,O): b=1/np.expm1(O); return np.stack([PI*(hat(s.e+o,s.kn,s.side)*(b[j]+fe(-s.e))[:,None]+hat(s.e-o,s.kn,s.side)*(b[j]+fe(s.e))[:,None])*s.de[:,None] for j,o in enumerate(O)])
    def solve(s,t,obj=None,rounds=60):
        from scipy.optimize import linprog
        K=Kn(NS,s.O,s.e,t)*s.de; obj=s.c if obj is None else obj; tol=2e-4*np.abs(K).sum(2).max(); R=[];r=[]; s.cut=s.cut[-400:]
        if s.theta and not any(i<0 for i,_,_ in s.cut): s.cut+=[(-1,j,s.lo<0) for j in range(len(s.OX))]
        if not s.cut: s.cut=[(i,j,s.hi>=0) for i in range(4) for j in range(len(s.O))]
        ad=lambda i,j,D:(R.append(-(D@s.A[j])+s.sb[j]*s.c),r.append(-(D@K[i,j]))) if i>=0 else (R.append(-(D@s.AX[j])+s.sx[j]*s.c),r.append(0.))
        add=lambda i,j,neg:ad(i,j,np.where(neg,s.hi,s.lo))
        cut=s.cut; s.cut=[]
        for q in cut: add(*q); s.cut.append(q)
        for it in range(rounds):
            z=linprog(obj,A_ub=np.array(R),b_ub=np.array(r),bounds=(0,None),method='highs')
            if z.status: return None
            g=z.x; H=(s.A@g)[None]-K; D=np.where(H<0,s.hi,s.lo); v=(D*H).sum(2)-s.sb*(s.c@g); bad=np.argwhere(v<-tol); bad=bad[np.argsort(v[tuple(bad.T)])[:60]]
            if not len(bad): return float(obj@g),g
            if len(R)>1100:                  # drop the constraints that are far from being active
                idx=np.argsort(np.array(r)-np.array(R)@g)[:600]; R[:]=[R[i] for i in idx]; r[:]=[r[i] for i in idx]; s.cut=[s.cut[i] for i in idx]
            for i,j in bad: q=(i,j,H[i,j]<0); s.cut.append(q); add(*q)
        return float(obj@g),g          # rounds used up: the factor of need() makes up for it
    def best(s,t0=(1.1,20.,.45),n=24,obj=None):
        from scipy.optimize import minimize
        many=isinstance(obj,list); sol=(lambda t:[s.solve(t,o) for o in obj]) if many else (lambda t:[s.solve(t,obj)])      # several curves: one weight p for all k, the largest value counts
        fn=lambda u:max(1e9 if z is None else z[0] for z in sol((u[0],np.exp(u[1]),u[2]))); u0=(t0[0],np.log(t0[1]),t0[2]); z=minimize(fn,u0,method='Nelder-Mead',options=dict(maxfev=n,xatol=.02,fatol=1e-4*fn(u0))); t=(float(z.x[0]),float(np.exp(z.x[1])),float(z.x[2])); return t,sol(t) if many else sol(t)[0]
def need(c,lo,hi,O,ns=NC,h0=.05,h1=.02,M=1500,each=False):   # smallest factor on g that makes (A) hold at these n and O; smallest margin of (B) divided by int g
    e,de=cells(c['E'],h0,h1,100.); R=spread(c,O,e)*de; G=cost(c); sb=subtr(O,c['theta'],hi)*G; K=Kn(ns,O,e,c['p'],M)*de; l,h=lo(e),hi(e); x=np.zeros(K.shape[:2])+.3
    for _ in range(14): D=np.where(x[:,:,None]*R[None]<K,h,l); x=(D*K).sum(2)/np.maximum((D*R[None]).sum(2)-sb,1e-12)
    O2=np.geomspace(.05,1.5*c['E'],50); B=((spread(c,O2,e)*de)@l-subtr(O2,c['theta'],hi)*G).min()/G
    if each: return x.max(0)
    return float(x.max()),float(B)
def refine(L,lo,hi,t,obj=None):       # same weight p, finer grids; boson energies at which the check asks for more become new constraints
    E=L.E; more=np.zeros(0); O=grid(E,70); best=None
    for _ in range(5):
        F=LP(E,lo,hi,L.side,L.theta,nO=60 if E<=60 else 45,h0=.04 if E<25 else .06 if E<=60 else .1,h1=.03,more=more); z=F.solve(t,obj,150) or L.solve(t,obj); c=dict(E=E,side=L.side,theta=L.theta,p=t,kn=F.kn,g=z[1]); x=need(c,lo,hi,O,NC[:10],.08,.03,700,True)
        if best is None or z[0]*max(1,x.max())<best[0]: best=(z[0]*max(1,x.max()),z)
        if x.max()<1.003: break
        more=np.append(more,O[np.argsort(-x)[:8]])
    return best[1]
def free_points(E,nO,ne,a=.05):
    O=[];X=[]
    for o in np.geomspace(a,E*.999,nO): r=E-o; x=np.unique(np.concatenate([r*np.linspace(0,1,ne)**2,np.linspace(0,min(r,10),ne)])); O+=[o]*len(x); X+=list(x)
    return np.array(O),np.array(X)
def free_rows(E,t,O,X,M=900,ns=NC):
    if len(O)>300: return np.concatenate([free_rows(E,t,O[i:i+300],X[i:i+300],M,ns) for i in range(0,len(O),300)])
    w=(2*np.arange(M)+1)*PI; p=pfun(t,M); W=w[:,None]/(w[:,None]**2+X[None]**2); m=np.arange(M)[:,None]; k=np.full(len(O),-1e9)
    for n in ns: q=(p/p[n])[:,None]; k=np.maximum(k,((2*O/(O*O+(2*PI*(n-m))**2)*(q-1)+2*O/(O*O+(2*PI*(n+m+1))**2)*(q+1))*W).sum(0)/w[n])
    return k
def free_spread(kn,O,X): b=1/np.expm1(O); return PI*(hat(O+X,kn,2)*(b+fe(-X))[:,None]+hat(X-O,kn,2)*(b+fe(X))[:,None])
def free_make(E):
    from scipy.optimize import linprog,minimize
    kn=np.concatenate([np.linspace(0,8,25)[:-1],np.geomspace(8,E,34)]); c=weights(kn,2); O,X=free_points(E,44,20); A=free_spread(kn,O,X)
    def sol(u): z=linprog(c,A_ub=-A,b_ub=-free_rows(E,(u[0],np.exp(u[1]),u[2]),O,X,500,NC[:12]),bounds=(0,None),method='highs'); return (z.fun,z.x) if z.status==0 else (1e9,None)
    z=minimize(lambda u:sol(u)[0],(1.,np.log(min(.7*E,60)),.55),method='Nelder-Mead',options=dict(maxfev=26,xatol=.02,fatol=1e-3)); t=(float(z.x[0]),float(np.exp(z.x[1])),float(z.x[2])); c0=dict(kind='free',E=E,side=2,theta=0.,p=t,kn=[float(x) for x in kn]); rng=np.random.default_rng(1); k=free_rows(E,t,O,X)
    for _ in range(12):          # points that violate the condition become new constraints
        g=linprog(c,A_ub=-A,b_ub=-k,bounds=(0,None),method='highs').x; c0['g']=[float(x) for x in g]; o=np.exp(rng.uniform(np.log(.02),np.log(E),2500)); x=rng.uniform(0,1,2500)**rng.choice([1,2,4],2500)*(E-o); a,b=free_points(E,61,23,.03); o=np.r_[o,a]; x=np.r_[x,b]; q=free_rows(E,t,o,x); B=free_spread(kn,o,x); bad=q>1.0005*(B@g)
        if not bad.any(): break
        bad&=(q/np.maximum(B@g,1e-300))>=np.sort(np.where(bad,q/np.maximum(B@g,1e-300),0))[-900:][0]; keep=(A@g-k)<.3*np.abs(k)+1e-9; A=np.vstack([A[keep],B[bad]]); k=np.r_[k[keep],q[bad]]
    return c0
def free_need(c,nO=61,ne=23,a=.03): O,X=free_points(c['E'],nO,ne,a); return float(np.concatenate([free_rows(c['E'],c['p'],O[i:i+400],X[i:i+400])/np.maximum(free_spread(np.array(c['kn']),O[i:i+400],X[i:i+400])@np.array(c['g']),1e-300) for i in range(0,len(O),400)]).max())
KAP=(1.,1.5,2.,3.,5.); EE=(15.,20.,30.,40.,60.,100.,200.); FE=(15.,20.,40.,100.,200.)
def finish(c,fac): c['g']=[float('%.6g'%(x*max(1.,fac)*1.002)) for x in c['g']]; c['C']=1/cost(c); return c
def grid(E,k=40,shift=0.): return np.concatenate([[.1+shift/3],np.geomspace(.4+shift,(E-5)*(1-shift/40),k)])
def test(x,G,E,lo,hi,side=1,theta=None,n=16):       # sharper test: smallest int g [Gamma-theta Gamma(0)] over all certificates found, corrected by its own check
    e0=np.linspace(-E,E,801); theta=.9*float(min(lo(e0))/hi(np.zeros(1))[0]) if theta is None else theta; L=LP(E,lo,hi,side,theta); y=np.linspace(0,E,4001); gi=lambda u:np.interp(u,x,G); d=y[1]; q=np.ones(len(y))*d; q[[0,-1]]/=2
    G=np.asarray(G,float); Gs=G.reshape(len(x),-1).T; obs=[]
    for G in Gs: obs.append((hat(-y,L.kn,1)*(gi(-y)*q)[:,None]).sum(0)+((hat(-y,L.kn,1)*(gi(y)*q)[:,None]).sum(0) if side==2 else 0)-theta*gi(0.)*L.c)
    t,z=L.best(obj=obs,n=n); best=None
    for ob in obs:       # g may differ from k to k, the weight p may not
        V,g=refine(L,lo,hi,t,ob); c=dict(E=E,side=side,theta=theta,p=t,kn=list(L.kn),g=list(g)); f,B=need(c,lo,hi,grid(E,40)); v=V*max(1.,f); best=(v,f,B,theta) if best is None or v>best[0] else best
    return best
def main():
    here=os.path.dirname(os.path.abspath(__file__)); t0=time.time(); mode=sys.argv[1] if len(sys.argv)>1 else 'check'; out=[]; ok=True
    if mode=='make':
        for kap in KAP:
            t=(1.1,20.,.45)
            for E in EE:
                for side,th in ((1,.9/kap),(2,0.)):
                    if side==2 and E!=40: continue
                    lo,hi=box(E,kap); L=LP(E,lo,hi,side,th); t,z=L.best(t,n=60 if E>60 else 28); z=refine(L,lo,hi,t); c=dict(kind='kappa',E=E,kappa=kap,side=side,theta=th,p=t,kn=[float(x) for x in L.kn],g=list(z[1])); f,B=need(c,lo,hi,grid(E)); c=finish(c,max(f,need(c,lo,hi,grid(E,26,.13),h0=.08,h1=.03,M=1100)[0],need(c,lo,hi,grid(E,33,.37))[0])); out.append(c); print('kappa %g E %g side %d: programme %.3f, factor of the check %.4f, C = %.3f, margin B %.1e, p (%.2f %.1f %.2f) %.0fs'%(kap,E,side,1/z[0],f,c['C'],B,*t,time.time()-t0),flush=True)
        for E in FE: c=free_make(E); f=free_need(c); c=finish(c,f); out.append(c); print('free E %g: factor %.4f C0 = %.3f %.0fs'%(E,f,c['C'],time.time()-t0),flush=True)
        json.dump(out,open(sys.argv[2],'w'))
    elif mode=='test':
        d=np.loadtxt(sys.argv[2]); T,E,kap=map(float,sys.argv[3:6]); d=d[np.argsort(d[:,0])]; V,f,B,th=test(d[:,0]/T,d[:,1:]/T,E/T,*box(E/T,kap)); print('largest V over the curves = %.3f (if it is below 1 and the curves cover EVERY k, pairing by bosons below E - 5 k T is excluded); factor of the check %.3f, subtraction %.2f Gamma(0)'%(V,f,th))
    else:
        cs=json.load(open(here+'/certificates.json')); tab={}; worst=0; badB=0; c1=c2=0; k=0; bad=[]
        for c in cs:
            if c['kind']=='free': f=free_need(c,47,19,.04); tab['free',c['E']]=c['C']; 
            else: lo,hi=box(c['E'],c['kappa']); f,B=need(c,lo,hi,grid(c['E'],26,.13),h0=.08,h1=.03,M=1100); badB=min(badB,B); tab[c['kappa'],c['E'],c['side']]=c['C']; k+=1; l2,h2=box(c['E'],1.5*c['kappa']); c2+=need(c,l2,h2,grid(c['E'],12),NC[:8],.15,.05,600)[0]>1
            worst=max(worst,f); bad+=[(c['kind'],c['E'],c.get('kappa'),round(f,4))] if f>1.0005 else []; c1+=f/.9>1; ok&=f<=1.0005 and abs(1/cost(c)-c['C'])<1e-4*c['C']
        fl=lambda x:'%.2f'%(np.floor(x*100)/100)
        print('needed max over -E <= w <= 0 of Gamma_k(w) - 0.9 Gamma_k(0)/kappa, in k_B T_c (floating point, rounded down)'); print('kappa    E ='+''.join('%8g'%E for E in EE))
        for kap in KAP: print('%-12g'%kap+''.join('%8s'%fl(tab[kap,E,1]) for E in EE)+'    both sides, nothing subtracted, E = 40: '+fl(tab[kap,40.,2]))
        print('no condition on the band, window [-E,E]: '+', '.join('E=%g: %s'%(E,fl(tab['free',E])) for E in FE)); print('largest factor asked for by the check %.4f (must be <= 1), smallest margin of (B) %.1e'%(worst,badB)); print('controls: g lowered by 10 per cent refused %d of %d; kappa raised by 1.5 refused %d of %d'%(c1,len(cs),c2,k)); ok&=(c1==len(cs)) and c2==k and badB>-1e-12
        print('refused:',bad) if bad else 0; print('bandrule:','PASS' if ok else 'FAIL'); sys.exit(not ok)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
if __name__=='__main__': main()
