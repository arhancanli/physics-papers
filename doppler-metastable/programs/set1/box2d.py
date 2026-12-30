# Independent control (no sampling): invariant law of the jump process in a momentum BOX |p_i| <= P (jumps that leave the box are suppressed),
# d = 1 and d = 2, recoil replaced by a lattice law with the same moments of order one to three per axis (-1,0,1 with 1/6,2/3,1/6).
# If a stationary law exists on the whole space the share of cold atoms (all |p_i| <= 12) tends to a positive number as P grows; otherwise to 0.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
w={-1:1/6,0:2/3,1:1/6}
def law(d,a,b,P):
    ax=np.arange(-P,P+1)+.5 if d==1 else np.arange(-P,P+1)+.25; n=len(ax); g=np.meshgrid(*([ax]*d),indexing='ij'); N=n**d
    ind=np.arange(N).reshape((n,)*d); ro=[];co=[];va=[]
    for i in range(d):
        for s in(1,-1):
            rate=1/((s*g[i]+a)**2+b*b)
            for k in np.ndindex(*([3]*d)):
                k=np.array(k)-1; wt=np.prod([w[q] for q in k]); J=-k; J[i]+=s
                src=[slice(max(0,-j),n-max(0,j)) for j in J]; dst=[slice(max(0,j),n-max(0,-j)) for j in J]
                f=ind[tuple(src)].ravel();t=ind[tuple(dst)].ravel();r=wt*rate[tuple(src)].ravel()
                ro+= [t,f];co+=[f,f];va+=[r,-r]
    A=sp.csr_matrix((np.concatenate(va),(np.concatenate(ro),np.concatenate(co))),shape=(N,N))
    c=ind[tuple([P]*d)];keep=np.delete(np.arange(N),c);W=np.ones(N);W[keep]=sl.spsolve(A[keep][:,keep].tocsc(),-A[keep][:,[c]].toarray().ravel(),permc_spec='COLAMD');W=W.reshape((n,)*d);W/=W.sum()
    cold=np.all([abs(x)<=12 for x in g],axis=0); return W[cold].sum(),(W*sum(x*x for x in g)).sum(),abs(W).min()>0 and W.min()>0
for a,b in((2.5,1.),(1.6,1.)):
    for d,Ps in((1,(15,30,60,120,2000)),(2,(15,22,30,42))):
        for P in Ps:
            c,e,pos=law(d,a,b,P);print(f"a={a} b={b} d={d} box={P} cold share={c:.5f} <p2>={e:.4g} positive={pos}",flush=True)
print("RESULT done")
