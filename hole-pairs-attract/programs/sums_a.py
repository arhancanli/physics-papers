# SUMS A: reads a trial state (integer amplitude, holes, flipped sites; one line per representative), spreads it over the 8 symmetries about a site
# (sign -1 for rotations by 90 degrees if there are four holes; this only fixes the trial state) and computes the four sums of Section 4 by explicit hops.
# Basis: (-1)^(|h1|+..+|hn|) c_h1 .. c_hn |F>; a hop has matrix element -1; exchange of two holes -1; the trial state is invariant under translations.
# usage: sums_a.py FILE...   (files of the folder states, unpacked; one_*.txt has one hole, four_*.txt four)
import sys
def parity(p):
    s=1;p=list(p)
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i];p[i],p[j]=p[j],p[i];s=-s
    return s
def normal(holes,F):                      # key: bytes x+64,y+64 of the holes in increasing order, then of the flipped sites, smallest hole at 0
    o=sorted(range(len(holes)),key=lambda i:holes[i]);x0,y0=holes[o[0]];k=[]
    for i in o:k+=[holes[i][0]-x0+64,holes[i][1]-y0+64]
    for x,y in sorted(F):k+=[x-x0+64,y-y0+64]
    return bytes(k),parity(o)
R=[lambda p:p,lambda p:(-p[1],p[0]),lambda p:(-p[0],-p[1]),lambda p:(p[1],-p[0])]
NB=((1,0),(-1,0),(0,1),(0,-1))
def run(fn):
    one=fn.split('/')[-1].startswith('one_');nh=1 if one else 4;odd=1 if one else -1
    amp={};ext=0
    for line in open(fn):
        l,r=line.split(';');l=l.split();z=int(l[0]);H=[tuple(map(int,q.split(','))) for q in l[1:]];F=[tuple(map(int,q.split(','))) for q in r.split()]
        if len(H)!=nh or len(set(H+F))!=len(H+F):raise SystemExit('bad line in '+fn)
        for f in (0,1):
            for k in range(4):
                g=(lambda p:R[k]((-p[0],p[1]) if f else p))
                key,s=normal([g(p) for p in H],[g(p) for p in F]);v=z*s*(odd if k&1 else 1)
                if key in amp:
                    if amp[key]!=v:raise SystemExit('inconsistent signs in '+fn)
                amp[key]=v
    N=T=B=A=0
    for key,v in amp.items():
        c=[(key[i]-64,key[i+1]-64) for i in range(0,len(key),2)];H=c[:nh];F=set(c[nh:]);HS=set(H)
        ext=max(ext,max(max(abs(x),abs(y)) for x,y in c))
        b=sum(1 for x,y in F for d,e in NB if (x+d,y+e) not in HS and (x+d,y+e) not in F)
        a=sum(1 for x,y in H for d,e in ((1,0),(0,1)) if (x+d,y+e) in HS)
        N+=v*v;B+=b*v*v;A+=a*v*v;t=0
        for i,(x,y) in enumerate(H):
            for d,e in NB:
                q=(x+d,y+e)
                if q in HS:continue
                G=set(F)
                if q in F:G.discard(q)      # value at the old place: 1 - d_q = 0
                else:G.add((x,y))           # value 1
                K=list(H);K[i]=q;k2,s=normal(K,G);w=amp.get(k2)
                if w is not None:t+=s*w
        T+=v*t
    return len(amp),ext,N,T,B,A
if __name__=='__main__':
    for fn in sys.argv[1:]:
        n,e,N,T,B,A=run(fn);print('CHECK',fn.split('/')[-1],'configurations',n,'extent',e,'N',N,'T',T,'B',B,'A',A,flush=True)
    print('RESULT done')
