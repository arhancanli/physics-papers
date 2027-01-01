"""The crossing formula in exact integers: for a given number of hops in each of the four time intervals (ends, Y, slice, X)
sum_z (weight of Z_XZ x Z_ZY) = sum over all pairs of histories of Z_XY x Z_0 of (weight) x (number of crossings).
Left side by transfer, right side by complete enumeration with the strand followed from X to Y."""
import itertools,random,resource
random.seed(7)
def run(L,E,T0,x,y,comp):
    ev=[]; 
    for k,m in zip(comp,('Y','S','X',None)): ev+=['h']*k+([m] if m else [])
    n=len(ev)
    # right side: copy1 b_y at Y, b*_z at S ; copy2 b_z at S, b*_x at X
    from collections import defaultdict
    def step(st,e,mode,z):
        out=defaultdict(int)
        for (a,b),w in st.items():
            if e=='h':
                for (p,q),t in E.items():
                    f=(1<<p)|(1<<q)
                    if (a>>p&1)!=(a>>q&1): out[(a^f,b)]+=w*t
                    if (b>>p&1)!=(b>>q&1): out[(a,b^f)]+=w*t
            elif e=='Y':
                if a>>y&1: out[(a^(1<<y),b)]+=w
            elif e=='X':
                if mode=='L' and not a>>x&1: out[(a|1<<x,b)]+=w
                if mode=='R' and not b>>x&1: out[(a,b|1<<x)]+=w
            else:
                if mode=='L': out[(a,b)]+=w
                elif (not a>>z&1) and (b>>z&1): out[(a|1<<z,b^(1<<z))]+=w
        return out
    def total(mode,z=0):
        st={(T0,T0):1}
        for e in ev: st=step(st,e,mode,z)
        return st.get((T0,T0),0)
    R=sum(total('R',z) for z in range(L)); W=total('L')
    # backward reachability for the enumeration
    ok=[None]*(n+1); ok[n]={(T0,T0)}
    full=[(a,b) for a in range(1<<L) for b in range(1<<L)]
    for i in range(n-1,-1,-1): ok[i]={s for s in full if any(t in ok[i+1] for t in step({s:1},ev[i],'L',0))}
    Sk=Sw=0; cmax=0; iS=ev.index('S'); iX=ev.index('X'); iY=ev.index('Y')
    def trace(states,hops):
        # D in the time layer i = between event i-1 and i ; layers 0..n
        d=[a^b for a,b in states]
        # start at X
        def go(site,i,dirn):
            k=0
            while True:
                # walk in layer i, direction dirn, until the event
                e=i if dirn>0 else i-1
                if ev[e]=='S': k+=1; i+=dirn; continue
                if ev[e]=='Y' and site==y: return k
                if ev[e]=='X' and site==x: raise Exception('back at X')
                h=hops.get(e)
                if h and site in h[0]:
                    o=h[0][0]+h[0][1]-site; up=d[e+1]>>o&1; dn=d[e]>>o&1; assert up!=dn
                    site=o; i,dirn=(e+1,1) if up else (e,-1); continue
                i+=dirn
        up=d[iX+1]>>x&1; dn=d[iX]>>x&1; assert up!=dn
        return go(x,iX+1,1) if up else go(x,iX,-1)
    def dfs(i,a,b,w,states,hops):
        nonlocal Sk,Sw,cmax
        if (a,b) not in ok[i]: return
        if i==n: k=trace(states,hops); assert k%2==1; Sk+=k*w; Sw+=w; cmax=max(cmax,k); return
        e=ev[i]
        if e=='h':
            for (p,q),t in E.items():
                f=(1<<p)|(1<<q)
                if (a>>p&1)!=(a>>q&1): hops[i]=((p,q),1); dfs(i+1,a^f,b,w*t,states+[(a^f,b)],hops)
                if (b>>p&1)!=(b>>q&1): hops[i]=((p,q),2); dfs(i+1,a,b^f,w*t,states+[(a,b^f)],hops)
            hops.pop(i,None)
        elif e=='S': dfs(i+1,a,b,w,states+[(a,b)],hops)
        elif e=='Y':
            if a>>y&1: dfs(i+1,a^(1<<y),b,w,states+[(a^(1<<y),b)],hops)
        else:
            if not a>>x&1: dfs(i+1,a|1<<x,b,w,states+[(a|1<<x,b)],hops)
    dfs(0,T0,T0,1,[(T0,T0)],{})
    assert Sw==W; return Sk,R,W,cmax
G=[(4,{(0,1):2,(1,2):3,(0,2):5,(2,3):7}),(4,{(0,1):1,(1,2):2,(2,3):3,(0,3):5}),(3,{(0,1):2,(1,2):3,(0,2):5}),(5,{(0,1):1,(1,2):2,(2,3):1,(3,4):3,(1,3):2})]
tot=ne=0; km=0; hm=0; per={}
for L,E in G:
    for _ in range(45):
        c=[random.choice((0,1,1,2)) for _ in range(4)]
        if sum(c)>(6 if L<5 else 5): continue
        T0=random.choice([s for s in range(1,1<<L) if 0<bin(s).count('1')<=L]); x,y=random.randrange(L),random.randrange(L)
        r=run(L,E,T0,x,y,c)
        if r[2]==0: continue
        tot+=1; ne+=r[0]!=r[1]; km=max(km,r[3]); hm=max(hm,sum(c)); per[L]=per.get(L,0)+1
print('cases with histories',tot,'| unequal',ne,'| most crossings',km,'| most hops',hm,'| cases by sites',per,'| peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>(20 if __import__('sys').platform=='darwin' else 10))
assert ne==0 and tot>=80 and km>=5
print('DONE')
