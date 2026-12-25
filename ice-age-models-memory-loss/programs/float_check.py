# Floating-point experiments (no proof): 10,000 random states of the cube Q in the oscillator model, with the forcing and without it; the same start for variants of the model; numbers for Figure 1.
# usage: float_check.py TABLE.gz PREFIX(of prepare1) K0 M OUT.npz
import sys, gzip, numpy as np
src,pre,K0,M,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]; h=1/M; T0=2140
F=np.fromfile(pre+'.bin').reshape(-1,6); par=np.fromfile(pre+'.par'); lam,m,VH=par[:3],par[3:6],par[8:10]; eh=np.exp(-lam*h); Vh=np.load(pre+'_Vhat.npy'); rng=np.random.default_rng(1)
def step(z,H,D,E1):   # one step with the label H; a change of sign of D inside the step is located by linear interpolation. returns z, D, H, mask, fraction of the step before the switch
    n=H[:,None]+(z-H[:,None])*eh; D1=n@m+E1; s=(D1<0)!=(H>.5); th=np.clip(D[s]/(D[s]-D1[s]+1e-300),0,1); n[s]+=(1-2*H[s])[:,None]*(1-np.exp(-lam*((1-th)*h)[:,None])); H=H.copy(); H[s]=1-H[s]; D1=n@m+E1; return n,D1,H,s,th
def run(n,E,Vhat,keep):
    z=rng.random((n,3)); i0=(K0-T0)*M; V=[]; on=[[] for _ in range(n)]; D=z@m+E[i0]; H=(D<0).astype(float); sp={}
    for i in range(i0,K0*M+1):
        a=K0-i*h; v=Vhat[i]+z[:,0]*VH[0]+z[:,2]*VH[1]
        if i%(M//4 if M>=4 else 1)==0 and keep: V.append(v[:keep].copy())
        if a in (2140,1940,1740,1440,1000,500,1): sp[a]=np.ptp(z,0).max()
        if i==K0*M: break
        z,D,H,s,th=step(z,H,D,E[i+1])
        if a<=1000:
            for q,x in zip(np.nonzero(s)[0],th):
                if H[q]>.5: on[q].append(a-x*h)
    return np.array(V),on,sp
V1,on,sp=run(10000,np.append(F[:,0],F[-1,1]),Vh,40); print('with forcing, 10000 random states of Q at 2140 ka: largest spread of a coordinate',{k:float('%.3g'%v) for k,v in sp.items()}); c=sorted(set(len(o) for o in on)); print('number of onsets after 1000 ka',c)
if len(c)==1: A=np.array(on); print('onsets',np.round(A.mean(0),1),'largest difference between two orbits %.3f kyr'%np.ptp(A,0).max())
E0=np.full(K0*M+1,-.05); V0m=np.full(K0*M+1,.8);   # insolation at its mean, I = J = 0: V^ = (z - x de)/(1 - x be) = 0.8, E = (a - b) V^ + d = -0.05
V2,on2,sp2=run(10000,E0,V0m,40); print('without forcing: largest spread',{k:float('%.3g'%v) for k,v in sp2.items()}); print('number of onsets',sorted(set(len(o) for o in on2)),'period %.1f kyr'%-np.mean(np.diff(on2[0])))
print('RESULT float check',"ok" if len(c)==1 and sp[1]<1e-4 and sp2[1]>.3 else "unexpected")
# paced model with the published parameters, start v=1 in state g
rows=[l.replace('D','E').split() for l in gzip.open(src,'rt').read().splitlines()[:2604]]; e,o,w=np.array([[float(x) for x in r[1:4]] for r in rows]).T; ph=np.radians(65); d=o; Hh=np.arccos(-np.tan(ph)*np.tan(d)); W=((1-e*np.sin(w))/(1-e*e))**2*(Hh*np.sin(ph)*np.sin(d)+np.cos(ph)*np.cos(d)*np.sin(Hh))
y=(W-W[:2601].mean())/W[:2601].std(); g=2000-np.arange(2000*32+1)/32; k=np.minimum(np.floor(g).astype(int),1999); s=g-k; yy=np.concatenate([[3*y[0]-3*y[1]+y[2]],y]); f=lambda q:yy[q+1]; p0,p1=f(k),f(k+1); d0,d1=(f(k+1)-f(k-1))/2,(f(k+2)-f(k))/2; I=p0*(1+2*s)*(1-s)**2+d0*s*(1-s)**2+p1*s*s*(3-2*s)+d1*s*s*(s-1)
v=1.; st=0; P=[]; onp=[]
for i in range(len(g)-1):
    P.append(v); 
    if st and I[i]<0: st=0
    if not st and I[i]>=0 and I[i]+v>5: st=1; onp.append(g[i])
    v+=(-I[i]/9+(1/30 if not st else -v/12))/32
print('paced model, floating-point onsets',[round(float(x),1) for x in onp if x<1000])
P=np.array(P); np.savez(out,V1=V1[:,:40],V2=V2[:,:40],P=P[::8],onP=np.array([x for x in onp if x<1000]),on1=np.array(on[0]))
