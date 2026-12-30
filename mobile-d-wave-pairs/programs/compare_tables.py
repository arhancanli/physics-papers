# compares the label tables of programs A and B up to symmetry: compare_tables.py n A B
import sys
n=int(sys.argv[1])
def can(a):
    im=[]
    for s in range(8):
        t=[]
        for i in range(n):
            x,y=a[2*i],a[2*i+1];x=-x if s&1 else x;y=-y if s&2 else y;t.append((y,x) if s&4 else (x,y))
        t.sort();o=t[0];im.append(tuple((x-o[0],y-o[1]) for x,y in t))
    return min(im)
def rd(f):
    d={}
    for l in open(f):
        if l[0]!="#": a=l.split();d[can(list(map(int,a[:2*n])))]=list(map(float,a[2*n:]))
    return d
A,B=rd(sys.argv[2]),rd(sys.argv[3]);d=max(abs(x-y) for k in A for x,y in zip(A[k],B[k])) if set(A)==set(B) else 1e9
print("%d holes: %d classes, largest difference of programs A and B %.1e"%(n,len(A),d));sys.exit(d>1e-9)
