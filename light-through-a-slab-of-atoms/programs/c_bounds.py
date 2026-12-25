# Bounds (3.4), (3.5), (3.9), (3.10) against layer doubling up to M = 2^20.
import importlib.util, os, numpy as np
sp=importlib.util.spec_from_file_location('L',os.path.join(os.path.dirname(os.path.abspath(__file__)),'c_layers.py')); R=importlib.util.module_from_spec(sp); sp.loader.exec_module(R); R.guard(); pi=np.pi
rng=np.random.default_rng(25); C1,C3=3.43,3.91; w=dict(T=0,R=0,na=0,TLL=0); bad=0; cnt=0; big=0
for i in range(160):
    k=10**rng.uniform(-2.4,-1); sn=0. if i%3==0 else rng.uniform(0,.95); q=k*sn; n=rng.uniform(1.05,2.6); r0=rng.choice([.03,.05,.1]); j=int(rng.integers(0,21)); L=R.Layer(k,q,r0); b0=4*pi/(n*n-1); ai=b0+4*pi/3
    beta=ai-L.self.real; Q=L.bloch(ai); M,t,rf=L.stack(ai,j); kap=L.kap; T,r=R.FP(Q,kap,M); sg=np.sin((Q-kap)/2); eta=.1661/(beta-.4143-8*pi*k*k); den=1-r-4*sg*eta
    if beta<.7 or den<=0: continue
    cnt+=1; big=max(big,M); e2=np.exp(2j*Q*M); Tn=t*np.exp(1j*kap); eA=4*sg*eta*(1+r)/den; a=abs(Tn-T)/eA
    b=abs(rf*np.exp(1j*kap)+r*(1-e2)/(1-r*r*e2))/(2*sg*eta*(3+r)/den)
    DJ=4.9*r0**2+(C1*k*k+C3*q*q)/r0+.1664*Q*Q; na=np.hypot(Q,q)/k; c=abs(na**2-n*n)/((n*n-1)*(DJ+b0*(Q*Q+k*k)/6)/(b0-DJ)) if DJ<b0 else 0
    Qn=np.sqrt(n*n*k*k-q*q); rn=(Qn-kap)/(Qn+kap); S=(1-rn**2)*np.exp(1j*Qn*M)/(1-rn**2*np.exp(2j*Qn*M)); rho=max(r,rn); d=abs(Tn-S)/(eA+(1+rho**2)/(1-rho**2)*abs(Q-Qn)*M+2*abs(r-rn)/(1-rho**2))
    for nm,x in zip(('T','R','na','TLL'),(a,b,c,d)): w[nm]=max(w[nm],x); bad+=x>1
    if max(a,b,c,d)>1: print('over 1: k %.5f sin %.2f n %.3f r0 %.2f M %d eA %.1e diff %.1e flux error %.1e'%(k,sn,n,r0,M,eA,abs(Tn-T),abs(t)**2+abs(rf)**2-1))
print('cases',cnt,'largest M',big,'violations',bad,'largest value/bound',{a:round(float(b),3) for a,b in w.items()}); assert bad==0
print('RESULT ok, mem MB %.0f'%R.rss(100))
