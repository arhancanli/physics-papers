# floating point. Lemma 3: ring = cylinder with c up triangles round and h chains. Largest |<a,b>| of unit vectors a, b in the ranges of V^(p,theta), V^(p',theta').
import numpy as np, sys, os, resource
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from ltqo import layer, par, chk
def run(model,c,hmax):
    N=3**c; pr=par(c); L={t:layer(model,c,t) for t in (0,1)}; G=L[0][1]
    sup=lambda A,B:(A.reshape(A.shape[0],-1).T@B.reshape(B.shape[0],-1)).reshape(N,N,N,N).transpose(0,2,1,3).reshape(N*N,N*N)
    SG=sup(G,G); S={(t,u):SG@sup(L[t][0],L[u][0]) for t,u in ((0,0),(0,1),(1,1))}; chk()
    P={k:np.eye(N*N) for k in S}; out=[]
    for h in range(1,hmax+1):
        n={}; 
        for k in S: P[k]=P[k]@S[k]
        f=abs(P[0,0]).max()
        for k in S: P[k]/=f
        R={k:(P[k]@SG).reshape(N,N,N,N).transpose(0,2,1,3).reshape(N*N,N*N) for k in S}; R[1,0]=R[0,1].T
        B={}
        for t in (0,1):
            for p in (0,1):
                idx=np.array([i for i in range(N*N) if pr[i//N]==p and R[t,t][i,i]>1e-13*R[t,t].diagonal().max()]); w,U=np.linalg.eigh(R[t,t][np.ix_(idx,idx)]); k=w>1e-11*w[-1]; B[p,t]=(idx,U[:,k]/np.sqrt(w[k]))
        ov=lambda x,y:np.linalg.norm(B[x][1].T@R[x[1],y[1]][np.ix_(B[x][0],B[y][0])]@B[y][1],2)
        out.append((max(ov((p,0),(p,1)) for p in (0,1)),max(ov((0,t),(1,u)) for t in (0,1) for u in (0,1)))); chk()
    print(f"{model} c={c}: chains 1..{hmax}: other flux, same parity: "+" ".join(f"{a:.4f}" for a,b in out)+" | other parity: "+" ".join(f"{b:.4f}" for a,b in out),flush=True)
for model in ('kagome','star'):
    for c in (2,3): run(model,c,9)
print("RESULT ring done; MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
