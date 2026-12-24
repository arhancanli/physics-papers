# Exact sums of the trial states with three holes, version A. A line of a state: amplitude, 3 holes ; flipped sites. The state is spread over the 8 symmetries about a site with
# the character A2 (rotations +1, reflections -1) and over all translations. Basis (-1)^(|h1|+|h2|+|h3|) c_h1 c_h2 c_h3 |F>: every hop -1, exchange of two holes -1 (Lemma 4.2 of the paper).
# usage: sums_a.py FILE...      configurations are stored as bytes, to save memory
import sys
NB=((1,0),(0,1),(-1,0),(0,-1))
def nf(H,F):                                                       # normal form as bytes, and the sign that sorts the holes
    o=sorted(range(3),key=lambda i:H[i]);inv=sum(o[j]>o[i] for i in range(3) for j in range(i));x,y=H[o[0]];r=[]
    for i in o:r+=[H[i][0]-x+100,H[i][1]-y+100]
    for p,q in sorted(F):r+=[p-x+100,q-y+100]
    return bytes(r),-1 if inv&1 else 1
def back(k):
    z=[(k[i]-100,k[i+1]-100) for i in range(0,len(k),2)];return z[:3],frozenset(z[3:])
def sums(fn):
    amp={}
    for l in open(fn):
        if not l.strip():continue
        a,b=l.split(';');a=a.split();z=int(a[0]);H=[tuple(map(int,p.split(','))) for p in a[1:]];F=[tuple(map(int,p.split(','))) for p in b.split()]
        for s in range(8):
            def T(p):
                x,y=p
                if s&4:x=-x
                for _ in range(s&3):x,y=-y,x
                return x,y
            k,sg=nf([T(p) for p in H],[T(p) for p in F]);v=z*sg*(-1 if s&4 else 1)
            if amp.setdefault(k,v)!=v:raise SystemExit('inconsistent '+fn)
    N=T=B=A=ext=0
    for k,v in amp.items():
        H,F=back(k);ext=max(ext,max(abs(c-100) for c in k));b=a=t=0
        for x,y in F:
            for d,e in NB:
                q=(x+d,y+e);b+=q not in F and q not in H
        for i in range(3):
            for j in range(i):a+=abs(H[i][0]-H[j][0])+abs(H[i][1]-H[j][1])==1
        for i,(x,y) in enumerate(H):
            for d,e in NB:
                q=(x+d,y+e)
                if q in H:continue
                K=list(H);K[i]=q;j,sg=nf(K,F-{q} if q in F else F|{(x,y)});t+=sg*amp.get(j,0)
        N+=v*v;B+=b*v*v;A+=a*v*v;T+=v*t
    return len(amp),ext,N,T,B,A
if __name__=='__main__':
    for fn in sys.argv[1:]:print('SUMS %s configurations %d extent %d N %d T %d B %d A %d'%((fn.replace('\\','/').split('/')[-1],)+sums(fn)),flush=True)
    print('RESULT done')
