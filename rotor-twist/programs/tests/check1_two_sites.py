# First internal check: harder adversary for (**) on the torus with 2 sites (double bond, full charge range), control without T n_j; (M),(*) at offset 1/2. < 150 MB.
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'check1_thermal.py')).read(); exec(src.split('S=Full(4,-2,2); S1')[0])
S=Full(2,-7,7); g=two; wg=wc=0
for U,T in ((.5,.2),(.5,1.),(1.,.1),(1.,.5),(1.,3.),(3.,.05),(3.,1.),(8.,.3),(8.,3.)):
    F0=S.F(U,J/2*lap(g,np.zeros(2)),T)
    def ratio(p,ent=1.):
        D=lap(g,p[:2]);l,v=np.linalg.eigh(D);l=np.maximum(l,0);t=np.abs(p[2:4]);s=np.exp(p[4:]); F,C=S.FG(U,J/2*D,T); n=np.einsum('xj,xy,yj->j',v,C,v.conj()).real
        cost=(J*l*s/2+t*t*(U/4+ent*T*n)/s).sum(); return 0. if cost<1e-7 else -((J*l*t*(1-t/2)*n).sum()-(F-F0))/cost
    o=[]
    for ent in (1.,0.):
        b=0
        for k in range(8):
            p0=np.concatenate([np.random.uniform(-np.pi,np.pi,2)*(k%2),np.random.uniform(.01,1,2),np.log(np.random.uniform(.05,1,2))])
            b=min(b,so.minimize(ratio,p0,args=(ent,),method='Nelder-Mead',options=dict(maxfev=400,adaptive=True)).fun)
        o.append(-b)
    wg=max(wg,o[0]);wc=max(wc,o[1]); print(f"two sites U={U} T={T}: needed/allowed {o[0]:.4f}, without entropy term {o[1]:.4f}  {time.time()-T0:.0f}s",flush=True)
print(f"RESULT (**) two sites worst {wg:.4f}; without T n_j {wc:.4f} -> control {'FAILS as it must' if wc>1 else 'does not fail'}; allowed/1.3: {1.3*wg:.3f}")
print("END")
