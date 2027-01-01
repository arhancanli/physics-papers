# geometry of the kagome torus, published orientation, pair functions; used by all programs
import itertools, resource, sys
def peak():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
def guard(lim=280):
    if peak()>lim: print("STOP memory",peak()); sys.exit(3)
class Torus:
    def __init__(s,A,B):
        s.A,s.B=A,B; s.V=3*A*B
        ix=lambda t,i,j:3*((i%A)*B+(j%B))+t
        s.ix=ix; s.tri=[]; s.bonds={}   # bonds[(x,y)] x->y published orientation, value (tri, g_K)
        for i in range(A):
            for j in range(B):
                a,b,c=ix(0,i,j),ix(1,i,j),ix(2,i,j); t=len(s.tri); s.tri.append((a,b,c))
                for p,q in((a,b),(b,c),(c,a)): s.bonds[(p,q)]=(t,1)
                a,b,c=ix(0,i,j),ix(1,i-1,j),ix(2,i,j-1); t=len(s.tri); s.tri.append((a,b,c))
                f=-1 if i%2==0 else 1
                for p,q,v in((a,b,1),(b,c,f),(c,a,f)): s.bonds[(p,q)]=(t,v)
        s.hex=[[ix(2,i+1,j),ix(1,i,j+1),ix(0,i,j+1),ix(2,i,j),ix(1,i,j),ix(0,i+1,j)] for i in range(A) for j in range(B)]
        assert len(s.bonds)==2*s.V
    def nb(s):
        n=[[] for _ in range(s.V)]
        for (p,q) in s.bonds: n[p].append(q); n[q].append(p)
        return n
def packings(V,bonds,k):
    """all sets of k disjoint oriented bonds, as sorted tuples"""
    first=[[] for _ in range(V)]
    for (p,q) in bonds: first[min(p,q)].append((p,q))
    out=[]
    def rec(x,used,left,cur):
        if left==0: out.append(tuple(cur)); return
        if (V-x-bin(used>>x).count('1'))<2*left: return
        if not used>>x&1:
            for (p,q) in first[x]:
                y=max(p,q)
                if not used>>y&1: rec(x+1,used|1<<x|1<<y,left-1,cur+[(p,q)])
        rec(x+1,used,left,cur)
    rec(0,0,k,[])
    return out
def psign(D):
    """sign that brings p1 q1 p2 q2 ... into increasing order"""
    w=[z for e in D for z in e]; s=1
    for i in range(len(w)):
        for j in range(i): 
            if w[j]>w[i]: s=-s
    return s
