# TEST: the second-order count of Section 1.4 at g=-1 (floating point, not part of the proof). Units t^2/J.
# At g=-1 all positions of the holes without broken bonds have the same energy. A hop has the element -1 (times the sign of the exchange of holes) and leads to a
# state with b broken bonds, which costs J b/2; a second hop leads back to a state without broken bonds. The matrix on normal forms at momentum zero is diagonalised,
# with positions of the holes in a window of side R+1; a smaller window can only raise the lowest eigenvalue.     usage: second_order.py
import sys,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
D=[(1,0),(0,1),(-1,0),(0,-1)];add=lambda p,d:(p[0]+d[0],p[1]+d[1])
def broken(H,F):return sum(add(f,d) not in H and add(f,d) not in F for f in F for d in D)
def hops(H,F):
    for i,x in enumerate(H):
        for d in D:
            y=add(x,d)
            if y not in H:yield H[:i]+(y,)+H[i+1:],frozenset(F-{y} if y in F else F|{x})
def norm(H):                                     # normal form and sign of the permutation
    o=sorted(range(len(H)),key=lambda i:H[i]);s=(-1)**sum(o[j]>o[i] for i in range(len(o)) for j in range(i));r=H[o[0]]
    return tuple((H[i][0]-r[0],H[i][1]-r[1]) for i in o),s
def lowest(start,R):
    idx={start:0};lst=[start];rows=[];q=0;fixed=0
    while q<len(lst):
        H=lst[q]
        for H1,F1 in hops(H,frozenset()):
            for H2,F2 in hops(H1,F1):
                K,s=norm(H2)
                if F2 or max(max(p[a] for p in K)-min(p[a] for p in K) for a in (0,1))>R:continue
                if K not in idx:idx[K]=len(lst);lst.append(K)
                rows.append((q,idx[K],-s*2/broken(H1,F1)))
                if q==0 and H2==H:fixed-=2/broken(H1,F1)           # back to the same place
        q+=1
    i,j,v=zip(*rows);M=sp.csr_matrix((v,(j,i)),shape=(len(lst),)*2);assert abs(M-M.T).max()<1e-12
    return len(lst),fixed,float(np.linalg.eigvalsh(M.toarray())[0] if len(lst)<400 else sl.eigsh(M,k=1,which='SA')[0][0])
n,f,e=lowest(((0,0),(1,0)),6);ok=abs(f+6)<1e-9 and abs(e+8)<1e-9;print('one pair:   held fixed %.4f  with its motion %.4f'%(f,e))
for R in (2,3,4,5):
    n,f,e=lowest(((0,0),(0,1),(1,0),(1,1)),R);print('four holes: square held fixed %.4f  with all motion, window %d x %d (%d normal forms) %.4f'%(f,R+1,R+1,n,e))
ok&=abs(f+16)<1e-9 and e<-25.7
print('RESULT',ok);sys.exit(0 if ok else 2)
