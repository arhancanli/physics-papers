# The gain of Lemma 5.1: probability that | |r1 u1 + r2 u2 + w|^2 - 1 | <= eta for independent uniform directions, against 2 eta.
# usage: geometry.py test (sphere, and the count of sectors) | control (circle: the bound must fail)
import numpy as np, sys
rng=np.random.default_rng(3)
def dirs(n,d): v=rng.normal(size=(n,d)); return v/np.linalg.norm(v,axis=1)[:,None]
def worst(d,eta):
    m=0
    for r1 in (0.5,1,1.4,2):
        for r2 in (0.5,1,1.4,2):
            for w in (0,0.02,0.5,1,1.7,2.4,3):
                e=np.zeros(d); e[-1]=w; v=np.maximum(np.linalg.norm(r1*dirs(100000,d)+e,axis=1),1e-12)
                lo=np.clip((1-eta-v*v-r2*r2)/(2*r2*v),-1,1); hi=np.clip((1+eta-v*v-r2*r2)/(2*r2*v),-1,1)   # axial cosine of u2
                p=((hi-lo)/2).mean() if d==3 else ((np.arcsin(hi)-np.arcsin(lo))/np.pi).mean(); m=max(m,p/(2*eta))
    return m
if sys.argv[1]=="test":
    q=[]
    for eta in (0.3,0.1,0.03,0.01,0.003,0.001): q.append(worst(3,eta)); print("sphere: eta = %.3f  largest probability / (2 eta) = %.4f"%(eta,q[-1]))
    print("sectors of diameter sqrt(eps), one fixed: number N of triples allowed by momentum conservation"); pr=[]
    for eps in (0.1,0.03,0.01,0.003,0.001,0.0003):
        n=1000000; u2=dirs(n,3);u3=dirs(n,3); s=np.array([0,0,1.])+u2+u3; k=np.linalg.norm(s,axis=1); n4=s/k[:,None]; sn=lambda u: np.sqrt(np.clip(1-(u*n4).sum(1)**2,0,1))
        half=np.sqrt(eps)*(sn(u2)+sn(u3)+np.sqrt(np.clip(1-n4[:,2]**2,0,1)))+4*eps; N=(4/eps)**2*(abs(k-1)<=half).mean(); pr.append((eps,N)); print("  eps = %.4f  N = %.3g  N eps = %.4g  N eps^1.5 = %.4g"%(eps,N,N*eps,N*eps**1.5))
    x=np.polyfit(np.log([a for a,_ in pr]),np.log([b for _,b in pr]),1)[0]; print("  fitted exponent %.3f (theory -3/2; a marginal vertex tolerates -1)"%x)
    print("RESULT OK" if max(q)<=1 and abs(x+1.5)<.06 else "RESULT NOT OK")
else:
    q=[]
    for eta in (0.1,0.03,0.01,0.003,0.001,0.0003): q.append(worst(2,eta)); print("circle: eta = %.4f  largest probability / (2 eta) = %.4f"%(eta,q[-1]))
    print("RESULT VIOLATION: on the circle the quotient grows without bound" if q[-1]>1.5*q[0] and q[-1]>1 else "RESULT NONE")
