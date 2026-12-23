# Pair magnet -(e^{iA}S+S- + h.c.) + 2 Dl S3S3 on 4x4: one flux quantum k = 1 spread uniformly, and two half quanta; does a charge-ordered competitor remove the cost near Dl = 1?
import numpy as np, itertools, scipy.sparse as sp, scipy.sparse.linalg as sl, resource
L=4; n=16; ix=lambda x,y:(x%L)*L+y%L; bs=[b for x in range(L) for y in range(L) for b in ((ix(x,y),ix(x+1,y)),(ix(x,y),ix(x,y+1)))]
def sec(k): b=np.array([v for v in range(1<<n) if bin(v).count('1')==k]); inv=-np.ones(1<<n,int); inv[b]=np.arange(len(b)); return b,inv
S={k:sec(k) for k in (8,7,6)}
def E(a,Dl):
    r=[]
    for k,(b,inv) in S.items():
        dg=np.zeros(len(b)); R=[];C=[];D=[]
        for (x,y),q in zip(bs,a):
            sx,sy=(b>>x&1)-.5,(b>>y&1)-.5; dg+=2*Dl*sx*sy; m=np.where((b>>y&1==1)&(b>>x&1==0))[0]; to=inv[b[m]^(1<<x)^(1<<y)]
            R+=[to,m];C+=[m,to];D+=[-np.exp(1j*q)*np.ones(len(m)),-np.exp(-1j*q)*np.ones(len(m))]
        H=sp.csr_matrix((np.concatenate(D),(np.concatenate(R),np.concatenate(C))),shape=(len(b),)*2)+sp.diags(dg); r.append(sl.eigsh(H,k=1,which='SA',tol=1e-9)[0][0])
    return min(r)
def l1(a):
    h=np.zeros((n,n),complex)
    for (x,y),q in zip(bs,a): h[x,y]+=np.exp(1j*q); h[y,x]+=np.exp(-1j*q)
    return 4-np.linalg.eigvalsh(h)[-1]
def uni(f): return np.array([v for x in range(L) for y in range(L) for v in ((-f*L*y if x==L-1 else 0.),f*x)])
for Dl in (0,1/9,.5,.9,.977,1.,1.1):
    e0=E(uni(0),Dl); print(f"Dl={Dl:.4f}: E(0)={e0:.4f}; (E(A)-E(0))/(l_1 V) for uniform flux k = 1, 2, 4, 8:",[round((E(uni(2*np.pi*k/16),Dl)-e0)/(16*l1(uni(2*np.pi*k/16))),4) for k in (1,2,4,8)],flush=True)
print("RESULT done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
