# TEST of the rules of Section 2: (1) hop rule and sign for 2 and 4 holes against ordinary fermions (Fock states) on open clusters;
# (2) the block of program B is Hermitian; (3) the lemma b(C) >= 2|q|-4 on random connected sets
import sys,os,random,importlib.util
def load(n):
    s=importlib.util.spec_from_file_location(n,os.path.join(os.path.dirname(os.path.abspath(__file__)),n+'.py'));m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
fc=load('sums_a');lw=load('bound_b');random.seed(5)
# Fock state: tuple of occupied orbitals (site index, spin) in fixed order, product of creation operators
def ann(st,o):
    if o not in st:return None
    i=st.index(o);return st[:i]+st[i+1:],(-1)**i
def cre(st,o):
    if o in st:return None
    n=sorted(st+(o,));i=n.index(o);return tuple(n),(-1)**i
def vec(H,F,sites,idx):
    st=tuple(sorted((idx[s],((s[0]+s[1])&1)^(s in F)) for s in sites));sg=(-1)**(sum(abs(x)+abs(y) for x,y in H))
    for h in reversed(H):
        o=[z for z in st if z[0]==idx[h]][0];st,e=ann(st,o);sg*=e
    return st,sg
bad=n=0
for nh in (2,4):
    for t in range(4000):
        W,Hh=random.choice([(4,3),(4,4),(5,3)]);sites=[(x,y) for x in range(W) for y in range(Hh)];idx={s:i for i,s in enumerate(sites)}
        H=random.sample(sites,nh);F=frozenset(s for s in sites if s not in H and random.random()<.4)
        i=random.randrange(nh);d=random.choice(fc.NB);y=(H[i][0]+d[0],H[i][1]+d[1])
        if y not in idx or y in H:continue
        st,s0=vec(H,F,sites,idx);sp=[z for z in st if z[0]==idx[y]][0][1]
        a,e1=ann(st,(idx[y],sp));b,e2=cre(a,(idx[H[i]],sp))          # c*_{x} c_{y}, coefficient -1 in H
        G=set(F);(G.discard(y) if y in F else G.add(H[i]));K=list(H);K[i]=y;st2,s1=vec(K,frozenset(G),sites,idx)
        n+=1;bad+=not(b==st2 and -s0*e1*e2*s1==-1)
print('hops compared with Fock states',n,'wrong',bad)
T,L,NS=lw.table(3,2,1,1,3,0);bl={}
for i in range(NS):
    for e,s,k in lw.moves(L[i]):
        j=T[e]
        if j<NS:bl.setdefault((i,j),[]).append((s,k))
hb=sum(sorted((s,(k+2)%4) for s,k in bl.get((j,i),[]))!=sorted(v) for (i,j),v in bl.items());print('block entries',len(bl),'not Hermitian',hb)
bc=m=0
for t in range(60000):
    q=(random.randint(0,9),random.randint(0,9));h1=(0,0);h2=q
    if abs(q[0])+abs(q[1])<5:continue
    C={random.choice([(1,0),(0,1),(1,1),(2,0),(0,2),(-1,0),(0,-1)])}-{h2}
    while C and not any(abs(x-q[0])+abs(y-q[1])<=2 for x,y in C):
        x,y=random.choice(sorted(C));d=random.choice([(1,0),(0,1),(1,0),(0,1),(-1,0),(0,-1)]);z=(x+d[0],y+d[1])
        if z not in (h1,h2) and -2<=z[0]<=q[0]+2 and -2<=z[1]<=q[1]+2:C.add(z)
    for r in range(random.randint(0,8)):
        x,y=random.choice(sorted(C));d=random.choice(fc.NB);z=(x+d[0],y+d[1])
        if z not in (h1,h2):C.add(z)
    b=sum((x+d,y+e) not in C and (x+d,y+e) not in (h1,h2) for x,y in C for d,e in fc.NB);m+=1;bc+=b<2*(q[0]+q[1])-4
print('connected sets near both holes',m,'below 2|q|-4:',bc);ok=bad==0 and hb==0 and bc==0 and n>1000 and m>10000;print('RESULT',ok);sys.exit(0 if ok else 2)
