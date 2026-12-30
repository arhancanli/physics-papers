# floating-point design: writes data/trial_vector.json (integer trial vector) and data/polynomials.json (rational polynomials). Nothing here is trusted; certificates_a.py and certificates_b.py check it exactly
import numpy as np, json, os
from scipy.optimize import linprog
os.makedirs("data",exist_ok=True)
AX=.5*np.array([[-1,1],[-1,1]]); AY=np.array([[0,1],[0,0.]]); Z=np.array([[0,1],[-1,0.]])
# patch: x=-3..3, y=-2..3 ; active y-bond (0,0)->(0,1) switched off; vortex pair = plaquettes with corners x=-1..1, y=0,1; y-bonds x<=-1, y=0->1 have sign -1
S=[(x,y) for y in range(-2,4) for x in range(-3,4)]; T=[(x,y) for y in range(-3,5) for x in range(-4,5)]
iT={r:k for k,r in enumerate(T)}; A=np.zeros((2*len(T),2*len(T)))
for (x,y) in T:
    i=iT[(x,y)]; A[2*i:2*i+2,2*i:2*i+2]+=Z
    for M,q,s in ((AX,(x+1,y),1.),(AY,(x,y+1),0. if (x,y)==(0,0) else (-1. if y==0 and x<0 else 1.))):
        if q in iT: j=iT[q]; A[2*j:2*j+2,2*i:2*i+2]+=s*M; A[2*i:2*i+2,2*j:2*j+2]-=s*M.T
idx=[2*iT[r]+a for r in S for a in (0,1)]; B=A[:,idx]; w,v=np.linalg.eigh(B.T@B); f=v[:,0]; f=np.round(f*1000).astype(int)
json.dump({"sites":S,"vector":[int(t) for t in f],"note":"components (c,d) per site; eta = d at (0,0)"},open("data/trial_vector.json","w"))
print("lambda_min",w[0]**.5,"rounded: |h f|/|f|",np.linalg.norm(B@f)/np.linalg.norm(f),"overlap",f[2*S.index((0,0))+1]/np.linalg.norm(f))
t1=[1.0,3.0,14.5,85.5,558.25,3851.75,27450.625]; t0=[1.0,3.0,14.0,84.0,569.25,4116.75,30989.0]; d=6
x=np.linspace(0,3,3001); P=np.array([x**(2*k) for k in range(d+1)]).T; r=linprog(t1,A_ub=-P,b_ub=-x-4e-4,bounds=[(None,None)]*(d+1),method="highs")
y=np.linspace(1,3,3001); Q=np.array([y**(2*k) for k in range(d+1)]).T; q=linprog([-t for t in t0],A_ub=Q,b_ub=y-4e-4,bounds=[(None,None)]*(d+1),method="highs")
R=lambda v:[[int(round(t*10**13)),10**13] for t in v]
json.dump({"p":R(r.x),"q":R(q.x),"note":"coefficients of lambda^k, k=0..6, numerator/denominator"},open("data/polynomials.json","w")); print("e* >=",2*(-q.fun-r.fun))
