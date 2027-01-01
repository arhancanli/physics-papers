# exact: where the radial cut l and the frame K meet (tile centre O). Rank of V: free labels -> (spins, own labels at the closed ends), modulo two primes
import itertools, numpy as np
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def rank(M,p):
    M=M%p; r=0
    for c0 in range(M.shape[1]):
        piv=np.nonzero(M[r:,c0])[0]
        if len(piv)==0: continue
        k=r+piv[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c0]),-1,p)%p; o=np.nonzero(M[:,c0])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c0],M[r]))%p; r+=1
        if r==M.shape[0]: break
    return r
def ear(m,end_parity=None):
    # triangles (O;u_i,u_{i+1}), i=0..m-1 : back step i, forward step i+1, outer leg i. ends 0 and m closed: own label is a row index. returns integer matrix
    rows={}; cols={z:{} for z in itertools.product(range(3),repeat=m)}
    T=[((0,0,0),1)]+[(tuple({i:s,(i+1)%3:3-s}.get(j,0) for j in range(3)),1 if s==1 else -1) for i in range(3) for s in (1,2)]  # cyclic order back(0), outer(1), forward(2)
    for pick in itertools.product(T,repeat=m):
        a=1; ok=True; spin=[]
        for i in range(m-1):
            f,b=pick[i][0][2],pick[i+1][0][0]
            if (f==0)==(b==0): ok=False; break
            spin.append(f or b)
        if not ok: continue
        for x,c in pick: a*=c
        e0,e1=pick[0][0][0],pick[-1][0][2]
        if end_parity is not None and (e1!=0)!=bool(end_parity): continue
        for z in itertools.product(range(3),repeat=m):
            if any((x[1]==0)==(l==0) for (x,_),l in zip(pick,z)): continue
            key=(e0,e1,tuple(spin),tuple(x[1] or l for (x,_),l in zip(pick,z))); k=rows.setdefault(key,len(rows)); cols[z][k]=cols[z].get(k,0)+a
    M=np.zeros((len(rows),len(cols)),dtype=np.int64)
    for j,z in enumerate(cols):
        for k,v in cols[z].items(): M[k,j]=v
    return M
for m in (1,2,3,4,5):
    M=ear(m); print(f"ear of {m} triangles, both ends closed: labels {M.shape[1]}, rank",[rank(M.copy(),p) for p in (1000003,1000033)])
for b in (0,1):
    for m in (1,2): 
        M=ear(m,b); print(f"corner of {m} triangles, second end (on l) with fixed parity {b}, first end (on K) free: labels {M.shape[1]}, rank",[rank(M.copy(),p) for p in (1000003,1000033)])
print("RESULT corner done")
