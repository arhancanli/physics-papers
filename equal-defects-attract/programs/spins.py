# 4 x 4 torus, spin 1/2, two missing spins, J = 1, J2 on diagonals: free energies of all kinds of pairs
import numpy as np, itertools as it, scipy.sparse as sp
def F(miss,J2,Ts):
    s=[x for x in range(16) if x not in miss]; p={x:i for i,x in enumerate(s)}; n=14; bonds=[]
    for x in s:
        for d,J in(((0,1),1.),((1,0),1.),((1,1),J2),((1,3),J2)):
            y=4*((x//4+d[0])%4)+(x%4+d[1])%4
            if y in p and J: bonds.append((p[x],p[y],J))
    E=[]; d=[(miss[1]//4-miss[0]//4)%4,(miss[1]-miss[0])%4]; im=[p[4*((d[0]-x//4)%4)+(d[1]-x%4)%4] for x in s]   # the turn by pi exchanges the two missing sites
    for m in range(n//2+1):
        B=np.array(sorted(sum(1<<i for i in c) for c in it.combinations(range(n),m))); D=np.zeros(len(B)); r=np.arange(len(B)); I=[];K=[];V=[]
        for a,b,J in bonds:
            df=((B>>a)^(B>>b))&1; D+=J*(.25-.5*df); k=r[df==1]; I.append(np.searchsorted(B,B[k]^((1<<a)|(1<<b)))); K.append(k); V.append(np.full(len(k),J/2))
        H=sp.csr_matrix((np.concatenate(V+[D]),(np.concatenate(I+[r]),np.concatenate(K+[r]))),shape=(len(B),)*2)
        q=np.searchsorted(B,sum(((B>>i)&1)<<im[i] for i in range(n)))
        for g in(1,-1):
            R=r[(r<q)|((r==q)&(g==1))]
            if not len(R): continue
            o=R==q[R]; v=np.where(o,1.,2**-.5); c=np.arange(len(R)); two=~o
            U=sp.csr_matrix((np.concatenate([v,g*v[two]]),(np.concatenate([R,q[R][two]]),np.concatenate([c,c[two]]))),shape=(len(B),len(R)))
            e=np.linalg.eigvalsh((U.T@H@U).toarray()); E+=[e] if m==n//2 else [e,e]
    E=np.concatenate(E); e=E.min(); assert len(E)==2**n; return [e]+[float(e-T*np.log(np.exp(-(E-e)/T).sum())) for T in Ts]
Ts=[.1,.5,2.]
import sys; bad=0
for J2 in(0.,.45,3.):
    f={d:F((0,4*d[0]+d[1]),J2,Ts) for d in((0,1),(1,1),(0,2),(1,2),(2,2))}; g={d:[round(float(a-b),4) for a,b in zip(f[d],f[0,1])] for d in f}; low=min(min(g[d]) for d in g if d!=(0,1))
    print('J2',J2,'' if J2<.5 else 'CONTROL (outside the theorem)','columns T = 0, .1, .5, 2; F(pair) - F(neighbours):',g,'neighbours lowest' if low>0 else 'neighbours NOT lowest',flush=True); bad+=(low<=0)==(J2<.5)
import resource; print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
print('spins.py:','FAILED' if bad else 'ALL PASSED'); sys.exit(bool(bad))
