# Exact diagonalisation, program 2.  usage: exact_2.py L g   (g = number of spin states)
import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, cmath
L=int(sys.argv[1]); g=int(sys.argv[2]); K=10.907143
sites=[(i,j) for i in range(L) for j in range(L)]; ix={s:k for k,s in enumerate(sites)}; n=len(sites); q=g+1; D=q**n
col=lambda x:(x[0]-x[1])%3; E=[(1,0),(0,1),(-1,1)]
dig=np.array([[(c//q**k)%q for k in range(n)] for c in range(D)],dtype=np.int8); occ=(dig>0).astype(np.int16)
vt=lambda t:((t[0],t[1]),(t[0]+1,t[1]),(t[0],t[1]+1)) if t[2]==0 else ((t[0]+1,t[1]),(t[0],t[1]+1),(t[0]+1,t[1]+1))
T=[t for t in itertools.product(range(-1,L),range(-1,L),(0,1)) if any(v in ix for v in vt(t))]
nt=np.zeros((D,len(T)),np.int16)
for a,t in enumerate(T):
    for v in vt(t): nt[:,a]+= occ[:,ix[v]] if v in ix else int(col(v)==0)
Fcl=((nt-1)**2).sum(1)                                  # H_cl = (V/4) F + const at mu = 3V/2
adj=[[b for b,s in enumerate(T) if b!=a and set(vt(s))&set(vt(t))] for a,t in enumerate(T)]
G=np.zeros((D,len(T)),np.int16)                         # energy F of the contour containing each triangle
for c in range(D):
    bad=set(np.nonzero(nt[c]!=1)[0]); 
    while bad:
        st=[bad.pop()]; comp=list(st)
        while st:
            a=st.pop()
            for b in adj[a]:
                if b in bad: bad.remove(b); st.append(b); comp.append(b)
        G[c,comp]=sum((int(nt[c,a])-1)**2 for a in comp)
rows=[];cols=[];vals=[]; cs=np.arange(D); before=np.cumsum(occ,1)
for s in sites:
    for d,e in enumerate(E):
        r=(s[0]+e[0],s[1]+e[1])
        if r not in ix: continue
        a,b=ix[s],ix[r]
        for f in range(1,q):
            m=(dig[:,a]==f)&(dig[:,b]==0); c=cs[m]; c2=c-f*q**a+f*q**b
            lo,hi=min(a,b),max(a,b); between=before[m][:,hi-1]-before[m][:,lo]   # fermion sign
            amp=-cmath.exp(1j*(0.7*d+1.1*f*(d-1)))*(1-2*(between%2))
            rows+=[c2,c]; cols+=[c,c2]; vals+=[amp,np.conj(amp)]
Hop=sp.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(D,D)); assert abs(Hop-Hop.getH()).max()<1e-12
wrong=np.zeros(D)
c0=np.array([int(col(s)==0) for s in sites]); wrong=(occ!=c0).mean(1)
for x in (0.005,0.01,0.015,1/55,0.03,0.05):
    H=x*Hop+sp.diags(Fcl/4.0); w,v=sl.eigsh(H,k=1,which='SA'); p=abs(v[:,0])**2
    EG=(p[:,None]*G).sum(0).max(); den=.25-(K-2)*x; bd=24*x*x/den**2 if den>0 else float('inf')
    print("RESULT L=%d flavours=%d t/V=%.4f max E[G]=%.5f bound=%.4f ok=%s wrong sites=%.5f"%(L,g,x,EG,bd,EG<=bd,(p*wrong).sum()),flush=True)
if D<=800:
    Hd=Hop.toarray()
    for x,T0 in ((0.005,0.01),(0.01,0.01),(0.01,0.02)):
        w,v=np.linalg.eigh(x*Hd+np.diag(Fcl/4.0)); b=np.exp(-(w-w[0])/T0); p=(abs(v)**2@b)/b.sum()
        print("RESULT thermal L=%d flavours=%d t/V=%.3f T/V=%.3f max E[G]=%.5f"%(L,g,x,T0,(p[:,None]*G).sum(0).max()))
