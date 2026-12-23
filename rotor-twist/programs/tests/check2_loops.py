# Second internal check: exhaustive/random test of the loop removal of Section 7 and the constants I_2, I_3. < 100 MB, seconds.
import itertools, random, mpmath as mp
random.seed(5)
def cycles(sites,hops,l0,per):
    """hops: list (u,v) in time order, times 1..n; charges l0 before the first hop. per: time circle. returns cycles as lists of (hop,next,sign,steps) , l per interval"""
    n=len(hops); l=[list(l0)]
    for u,v in hops: q=l[-1][:]; q[u]-=1; q[v]+=1; l.append(q)
    assert l[-1]==list(l0)
    part={}
    for i,(u,v) in enumerate(hops):                    # arrival at v: k-1 -> k
        k=l[i+1][v]; rng=(list(range(i+1,n))+list(range(0,i))) if per else list(range(i+1,n))
        if k>=1: j=next(j for j in rng if hops[j][0]==v and l[j][v]==k); part[i]=(j,+1)   # next jump k -> k-1
        else:
            rb=(list(range(i-1,-1,-1))+list(range(n-1,i,-1))) if per else list(range(i-1,-1,-1))
            j=next(j for j in rb if hops[j][0]==v and l[j+1][v]==k-1); part[i]=(j,-1)       # latest earlier jump k -> k-1
    assert sorted(j for j,_ in part.values())==list(range(n)),'not a permutation'
    seen=set(); cyc=[]
    for i in range(n):
        if i in seen: continue
        c=[];a=i
        while a not in seen: seen.add(a); c.append((a,)+part[a]); a=part[a][0]
        cyc.append(c)
    return cyc,l
def check(sites,hops,l0,per,wind):
    cyc,l=cycles(sites,hops,l0,per); n=len(hops); W=sum(wind(h) for h in hops); w=[sum(wind(hops[a]) for a,_,_ in c) for c in cyc]; assert sum(w)==W
    for c in cyc:
        cov=[[0]*sites for _ in range(n+1)]            # signed number of arcs of the cycle over interval t (between hop t-1 and t)
        for a,b,s in c:
            v=hops[a][1]; t=[(a+1+q)%(n) if per else a+1+q for q in range((b-a)%n if per else b-a)] if s>0 else [(b+1+q)%n if per else b+1+q for q in range((a-b)%n if per else a-b)]
            for q in t: cov[q][v]+=s
            assert len(t)>0
        if per: cov[n]=cov[0]
        for t in range(n+1):
            for x in range(sites):
                m=abs(cov[t][x]); L=l[t][x]; assert m<=abs(L) and (m==0 or cov[t][x]*L>0) and L*L-(abs(L)-m)**2>=m      # weight inequality
        rest=[[l[t][x]-cov[t][x] for x in range(sites)] for t in range(n+1)]; gone={a for a,_,_ in c}
        for t,(u,v) in enumerate(hops):                # the rest is an admissible configuration
            d=[rest[t+1][x]-rest[t][x] for x in range(sites)]; e=[0]*sites
            if t not in gone: e[u]-=1; e[v]+=1
            assert d==e
        if not per: assert rest[0]==[0]*sites==rest[n]
        disp=sum(wind(hops[a]) for a in gone); assert (disp!=0)<=(sum(1 for a in gone)>=sites if sites<9 else True)
    return any(w)
cnt=[0,0]
for L,nm in ((3,8),(4,6)):                             # all closed hop sequences on rings, start |0>
    ev=[(i,(i+1)%L) for i in range(L)]+[((i+1)%L,i) for i in range(L)]; wd=lambda h,L=L:(1 if h==(L-1,0) else -1 if h==(0,L-1) else 0)
    for n in range(2,nm+1):
        for h in itertools.product(ev,repeat=n):
            q=[0]*L
            for u,v in h: q[u]-=1; q[v]+=1
            if any(q): continue
            cnt[0]+=1; cnt[1]+=check(L,list(h),[0]*L,False,wd)
            l0=[random.randint(-2,2) for _ in range(L)]; check(L,list(h),l0,True,wd)
print('all closed sequences checked',cnt[0],'with winding cycles',cnt[1],'(T=0 and time circle with random start charges)')
assert cnt[0]==75622      # number in Section 10.4
nb={}; L=3                                              # random long sequences on the 3x3 torus
S=lambda a,b:(a%3)*3+b%3; ev=[(S(a,b),S(a+x,b+y)) for a in range(3) for b in range(3) for x,y in ((1,0),(-1,0),(0,1),(0,-1))]
wd=lambda h:(1 if h[0]//3==2 and h[1]//3==0 else -1 if h[0]//3==0 and h[1]//3==2 else 0); k=0
for _ in range(4000):
    h=[random.choice(ev) for _ in range(random.randint(4,24))]; q=[0]*9
    for u,v in h: q[u]-=1; q[v]+=1
    while any(q):                                       # close the sequence by moving charge along lines
        u=next(i for i in range(9) if q[i]>0); t=next(i for i in range(9) if q[i]<0)
        v=S((t//3) if t//3!=u//3 else u//3, u%3 if t//3!=u//3 else t%3); h.append((u,v)); q[u]-=1; q[v]+=1
    check(9,h,[0]*9,False,wd); check(9,h,[random.randint(-3,3) for _ in range(9)],True,wd); k+=1
print('random sequences on 3x3 checked',k)
mp.mp.dps=20
for d in (2,3):
    f=lambda t:(mp.exp(-2*t)*mp.besseli(0,2*t))**d/mp.sqrt(mp.pi*t); I=2*mp.quad(lambda s:s*f(s*s),[0,1,2,4,8,16,32,64,128]); 
    A=128**2; a=[1,mp.mpf(1)/16,mp.mpf(9)/512]           # tail: (4 pi t)^(-d/2)(1+1/(16t)+9/(512 t^2)..)^d
    I+=mp.quad(lambda x:((4*mp.pi)**(-mp.mpf(d)/2)/mp.sqrt(mp.pi))*(a[0]+a[1]*x+a[2]*x*x)**d*x**((d+1)/mp.mpf(2)-2),[0,mp.mpf(1)/A])
    assert abs(I-{2:mp.mpf('0.642882'),3:mp.mpf('0.455344')}[d])<1e-6; print('d',d,'I_d',mp.nstr(I,10),'I^-2',mp.nstr(I**-2,8),'U/J below',mp.nstr(2*I**-2,8))
k=mp.mpf(1)/(4.25*.1); q=mp.besseli(1,k)/mp.besseli(0,k); q2=mp.besseli(2,k)/mp.besseli(0,k); assert abs(-20*mp.log(q)-5.81)<.005 and abs(-5*mp.log(q2)-5.05)<.005 and abs(1/(2e4*8.613e-6)-5.80)<.006 and abs(1/(2e4*4.970e-6)-10.06)<.001   # Section 10.3
print('Jiang et al.: kappa',mp.nstr(k,6),'I1/I0',mp.nstr(q,6),'U/J from n=1',mp.nstr(-20*mp.log(q),6),'from n=2',mp.nstr(-5*mp.log(q2),6))
print('Teichmann g=1e4: U/E_J =1/(2 g x), and with sqrt(g(g+1)):',[ (round(1/(2e4*x),4),round(1/(2*(1e4*10001)**.5*x),4)) for x in (8.613e-6,4.970e-6)])
print('RESULT loops and constants done')
