# Random test of Lemmas 4.1 to 4.3 (m = 0) and 6.1.  usage: slide_nn_1.py seed count [control]
# Any violation raises AssertionError.  With a third argument the inside of the contour is not shifted: this control must fail,
# and it prints the violated test: REFUSED ('F', F(n'), F(n), F_gamma), where F(n') should be F(n)-F_gamma.
import random, sys
from collections import deque
random.seed(int(sys.argv[1])); NC=int(sys.argv[2]); BREAK=len(sys.argv)>3
if BREAK: sys.excepthook=lambda t,v,b: print("REFUSED",v) if t is AssertionError else sys.__excepthook__(t,v,b)
L=12; P=5; R=range(-P,L+P); E=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
col=lambda x:(x[0]-x[1])%3           # nearest neighbours have different colours, e1 shifts colour by +1
S=[(i,j) for i in R for j in R]; SS=set(S); inb=lambda x:0<=x[0]<L and 0<=x[1]<L
def verts(t):
    i,j,k=t; return ((i,j),(i+1,j),(i,j+1)) if k==0 else ((i+1,j),(i,j+1),(i+1,j+1))
T=[(i,j,k) for i in R for j in R for k in (0,1) if all(v in SS for v in verts((i,j,k)))]; TS=set(T); V={t:verts(t) for t in T}
at={x:[] for x in S}
for t in T:
    for v in V[t]: at[v].append(t)
en={t:[s for s in T if s!=t and len(set(V[s])&set(V[t]))==2] for t in T}
add=lambda x,a:(x[0]+a[0],x[1]+a[1])
def tshift(t,a): return (t[0]+a[0],t[1]+a[1],t[2])
def contours(n):
    B={t for t in T if sum(n[v] for v in V[t])!=1}; out=[]
    while B:
        q=[B.pop()]; g=set(q)
        while q:
            t=q.pop()
            for v in V[t]:
                for s in at[v]:
                    if s in B: B.remove(s); g.add(s); q.append(s)
        out.append(g)
    return out
stat=dict(cont=0,maxM=0,maxD=0,minF=99,inter=0,minrow=99)
for it in range(NC):
    n={x:int(col(x)==0) for x in S}
    for _ in range(random.randint(0,3)):         # shifted patches
        c0=(random.randrange(1,L-1),random.randrange(1,L-1)); r=random.randint(1,4); f=random.randint(1,2)
        for x in S:
            dx,dy=x[0]-c0[0],x[1]-c0[1]
            if inb(x) and max(abs(dx),abs(dy),abs(dx+dy))<=r: n[x]=int(col(x)==f)
    for _ in range(random.randint(0,8)):
        x=(random.randrange(L),random.randrange(L)); n[x]^=1
    cs=contours(n)
    for g in cs:
        stat['cont']+=1; Vg={v for t in g for v in V[t]}; Vb=Vg|{add(v,e) for v in Vg for e in E}
        comp={}; reps=[]
        for t0 in T:                             # components of the complement; T[0] is far outside
            if t0 in g or t0 in comp: continue
            reps.append(t0); comp[t0]=len(reps)-1; q=[t0]
            while q:
                t=q.pop()
                for s in en[t]:
                    if s not in g and s not in comp: comp[s]=comp[t]; q.append(s)
        ph={}
        for t,c in comp.items():
            if set(V[t])&Vg:
                occ=[col(v) for v in V[t] if n[v]]; assert len(occ)==1; assert ph.setdefault(c,occ[0])==occ[0],"phase not constant"
        fs=ph[0]      # phase just outside the contour
        sh={c:[(0,0),(-1,0),(0,-1)][(ph[c]-fs)%3] for c in range(len(reps))}   # colour f -> fs
        if BREAK: sh={c:(0,0) for c in sh}
        # (-1,0): colour-1 ; (0,-1): colour+1 -> f=2 goes to 0
        img={}
        for x in S:
            if x not in Vb:
                c=comp[at[x][0]]; w=add(x,sh[c]); assert w not in img; img[w]=x
                if c: assert inb(x) and inb(w); stat['inter']+=1
        n1={w:(n[img[w]] if w in img else int(col(w)==fs)) for w in S}
        assert all(n1[w]==n[w] for w in S if not inb(w)),'frozen sites'
        F=lambda m:sum((sum(m[v] for v in V[t])-1)**2 for t in T)
        Fg=sum((sum(n[v] for v in V[t])-1)**2 for t in g); stat['minF']=min(stat['minF'],Fg)
        assert F(n1)==F(n)-Fg,("F",F(n1),F(n),Fg)
        assert 6*(sum(n.values())-sum(n1.values()))==sum(sum(n[v] for v in V[t])-1 for t in g)
        ed=[(x,add(x,e)) for x in S for e in E[:3] if inb(x) and inb(add(x,e))]
        mv=[(x,y) for x,y in ed if n[x]!=n[y]]; M=sum(1 for x,y in mv if x in Vb or y in Vb)
        far=len(mv)-M; far1=sum(1 for x,y in ed if n1[x]!=n1[y] and x in img and y in img)
        assert far==far1,("hop matching",far,far1)
        for x,y in ed:
            if x in img and y in img: assert comp[at[img[x]][0]]==comp[at[img[y]][0]]
        stat['maxM']=max(stat['maxM'],M/Fg)
        Dg=len(g)+sum(1 for c in comp.values() if c!=0); stat['maxD']=max(stat['maxD'],Dg/len(g)**2)
        for key in (lambda t:t[0],lambda t:t[1],lambda t:t[0]+t[1]+t[2]):
            rows={}
            for t in g: rows[key(t)]=rows.get(key(t),0)+1
            stat['minrow']=min(stat['minrow'],min(rows.values()))
print("RESULT all tests passed",{k:(round(v,4) if isinstance(v,float) else v) for k,v in stat.items()})
