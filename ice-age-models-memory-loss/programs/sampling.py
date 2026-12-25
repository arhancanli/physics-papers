# Floating-point cross-check (no proof): random orbits against the certified windows and differences. Oscillator model: random states in the trap at 1440 ka and random common perturbations p allowed in the theorem.
# Paced model: random and corner parameters, random starts, random changes of the insolation allowed in the theorem. usage: sampling.py TABLE.gz PREFIX(of prepare1) K0 M COLLECT.log
import sys, gzip, ast, numpy as np
src,pre,K0,M=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); txt=open(sys.argv[5]).read(); g=lambda k: ast.literal_eval(txt.split(k)[1].split(']')[0].strip()+']'); WO,WP=g('oscillator windows'),g('paced windows'); rng=np.random.default_rng(7); h=1/M; bad=0
F=np.fromfile(pre+'.bin').reshape(-1,6)[:,0]; par=np.fromfile(pre+'.par'); lam,m,VH=par[:3],par[3:6],par[8:10]; eh=np.exp(-lam*h); c=np.array([.2353,.0698,.0005]); i0=(K0-1440)*M; F=np.append(F,np.fromfile(pre+'.bin').reshape(-1,6)[-1,1]); t=np.arange(K0*M+1)*h; mx={1000:0,500:0,0:0}; lo=np.full(14,1e9); hi=-lo
def step(z,H,D,E1):   # one step with the label H; a change of sign of D inside the step is located by linear interpolation. returns z, D, H, mask, fraction of the step before the switch
    n=H[:,None]+(z-H[:,None])*eh; D1=n@m+E1; s=(D1<0)!=(H>.5); th=np.clip(D[s]/(D[s]-D1[s]+1e-300),0,1); n[s]+=(1-2*H[s])[:,None]*(1-np.exp(-lam*((1-th)*h)[:,None])); H=H.copy(); H[s]=1-H[s]; D1=n@m+E1; return n,D1,H,s,th
for r in range(40):
    T=np.exp(rng.uniform(0,np.log(400))); w=2*np.pi/T; A=min(5e-5,3e-4/w); p=A*np.sin(w*t+rng.uniform(0,6.3)) if r%4 else A*np.sign(np.sin(2*np.pi*t/400+r)); z=c+.01*np.where(rng.random((50,3))<.5,rng.uniform(-1,1,(50,3)),rng.choice([-1.,1.],(50,3))); on=[[] for _ in z]; D=z@m+F[i0]+p[i0]; H=(D<0).astype(float)
    for i in range(i0,K0*M+1):
        a=K0-i*h
        if a in mx: mx[int(a)]=max(mx[int(a)],np.ptp(z[:,0]*VH[0]+z[:,2]*VH[1]))
        if i==K0*M: break
        z,D,H,s,th=step(z,H,D,F[i+1]+p[i+1])
        if a<=1000:
            for q,x in zip(np.nonzero(s)[0],th):
                if H[q]>.5: on[q].append(a-x*h)
    for o in on:
        if len(o)!=14: bad+=1; continue
        o=np.array(o); lo=np.minimum(lo,o); hi=np.maximum(hi,o); bad+=int(any(not(x-.04<=y<=X+.04) for y,(x,X) in zip(o,WO)))
print('oscillator model: 2000 orbits, outside the windows or wrong number:',bad,'; largest differences of V for the same p',{k:float('%.2g'%v) for k,v in mx.items()}); b1=bad; ok=mx[1000]<=6.8e-4 and mx[500]<=5.3e-5 and mx[0]<=7.8e-6
rows=[l.replace('D','E').split() for l in gzip.open(src,'rt').read().splitlines()[:2604]]; e,o,w=np.array([[float(x) for x in r[1:4]] for r in rows]).T; ph=np.radians(65); Hh=np.arccos(-np.tan(ph)*np.tan(o)); W=((1-e*np.sin(w))/(1-e*e))**2*(Hh*np.sin(ph)*np.sin(o)+np.cos(ph)*np.cos(o)*np.sin(Hh)); y=(W-W[:2601].mean())/W[:2601].std()
n=16; age=2000-np.arange(1999*n+1)/n; k=np.minimum(np.floor(age).astype(int),1999); s=age-k; yy=np.concatenate([[3*y[0]-3*y[1]+y[2]],y]); f=lambda q:yy[q+1]; p0,p1=f(k),f(k+1); d0,d1=(f(k+1)-f(k-1))/2,(f(k+2)-f(k))/2; I0=p0*(1+2*s)*(1-s)**2+d0*s*(1-s)**2+p1*s*s*(3-2*s)+d1*s*s*(s-1)
mid=np.array([9,30,12,0,5.]); rad=np.array([.045,.15,.06,.005,.025]); bad=0; mx={900:0,500:0,1:0}
for r in range(150):
    u=rng.uniform(-1,1,5); u=np.sign(u) if r%2 else u; ti,tg,td,J0,V0=mid+u*rad; w=2*np.pi/np.exp(rng.uniform(0,np.log(100))); A=min(.0048,.0168/w); I=I0+A*np.sin(w*age+rng.uniform(0,6.3)); v=rng.uniform(0,10,20); st=rng.random(20)<.5; on=[[] for _ in v]; E=np.exp(-1/n/td)
    for i in range(len(age)-1):
        a=age[i]
        if a in mx: mx[int(a)]=max(mx[int(a)],np.ptp(v))
        x=(I[i]+I[i+1])/2; vn=np.where(st,v*E-x/ti*td*(1-E),v+(1/tg-x/ti)/n); st=st&(I[i+1]>=J0); tr=~st&(I[i+1]>=J0)&(I[i+1]+vn>V0)
        for q in np.nonzero(tr)[0]:
            f0=I[i]+v[q]-V0; f1=I[i+1]+vn[q]-V0; th=f0/(f0-f1) if f0<0 else 1.; on[q].append(a-th/n); re=(1-th)/n; vn[q]-=re*(vn[q]/td+1/tg)
        st=st|tr; v=vn
    mx[1]=max(mx[1],np.ptp(v))
    for o in on: o=[x for x in o if x<975]; bad+=int(len(o)!=13 or any(not(x-.07<=y<=X+.07) for y,(x,X) in zip(o,WP)))
print('paced model: 3000 orbits, outside the windows or wrong number:',bad,'; largest differences of v',{k:float('%.2g'%v) for k,v in mx.items()}); ok=ok and mx[900]<=.64 and mx[500]<=.022 and mx[1]<=8.6e-4
print('RESULT sampling','ok' if ok and bad==0 and b1==0 else 'UNEXPECTED')
