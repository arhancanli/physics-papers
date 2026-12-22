"""Upper bound for I_3, PROGRAM B: direct triple upper sum over n^3 cells (i<=j<=k with multiplicities), integer table of g from mpmath interval arithmetic.
Cell value = g at the corner nearest to 0; the cube of the first m cells is replaced by the same corner estimate, derived in integral_d3_a.py."""
import numpy as np, mpmath as mp
iv=mp.iv; iv.prec=70; n,m,b,sh=800,20,20,6
up=lambda x:int(mp.ceil(x.b)); co=np.array([up(iv.cos(iv.pi*i/n)*2**b)+1 for i in range(n)],dtype=np.int64); top=(3*2**b)>>sh; T=np.zeros(top+2,dtype=np.int64)
for j in range(top-1):
    x=iv.mpf((j+1)<<sh)/(3*2**b)
    if x.b<1: T[j]=up(x*iv.sqrt((1+x)/(1-x))*2**30)
T[top-1:]=2**62; tot=0
for i in range(n):
    s=co[i]+co[i:,None]+co[None,i:]; k=n-i; w=np.triu(np.full((k,k),6,dtype=np.int64),1); w[np.arange(k),np.arange(k)]=3; w[0,:]=3; w[0,0]=1      # i=j<k:3, i<j=k:3, i=j=k:1, i<j<k:6
    if i<m: w[:m-i,:m-i]=0
    v=np.where(s>0,T[np.maximum(s,0)>>sh],0); assert int(v[w>0].max(initial=0))<2**40; tot+=int((v*w).sum())
D=iv.pi*m/n; corner=iv.sqrt(12/(1-D*D/12))*3*iv.pi*D*D/4/iv.pi**3; r=iv.mpf(tot)/2**30/iv.mpf(n)**3+corner; print("B: I_3 <=",mp.nstr(r.b,8)); assert r.b<mp.mpf("0.3540"); print("RESULT INT B OK: I_3<0.3540")
