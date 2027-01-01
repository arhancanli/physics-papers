"""rays.py WEIGHTS.. : (1) the largest value of cost - eta*m over all rays with m edges, from the stored weights, exact integers, own cost rules written from Section 8.1;
(2) Remark 8.2 (the path that passes below A)."""
import sys
worst=[]
for line,fn in zip('ABC',sys.argv[1:]):
    w=[int(x) for x in [l for l in open(fn) if l.startswith('W')][-1][1:].replace('|',' ').split()]; assert len(w)==96 and min(w)>0
    def H(K,t,n,k): return w[((K*2+t)*4+min(n,3))*3+min(max(k,0),4)//2]
    two=H(2,0,3,4); assert two==H(2,1,3,4)                                        # 2 eta
    best={}
    def put(kind,name,c,m):                                                       # 2(cost-eta m)
        v=2*c-two*m
        if kind not in best or v>best[kind][0]: best[kind]=(v,name,m)
    for t in (0,1):
        for n in range(0,8):                                                      # n edges of the ray are cut already
            for m in range(0,40):                                                 # m edges up to the corner are left, then the overshoot
                if n+m==0: continue
                c=0; done=0; tot=m+1
                if n==0:                                                          # K0, or K1 if the number of edges behind the first one (m, overshoot included) is odd
                    K=m%2; c+=H(K,t,0,m-1); done=1+K
                elif tot%2:
                    if n==1: continue                                             # never: behind K0 an even number is left
                    c+=H(3,t,n,m-1); done=1
                while done<tot: c+=H(2,t,n+done,m-done-1); done+=2
                assert done==tot
                put('whole ray' if n==0 else 'ray partly cut',('left','right')[t]+' corner, %d edges cut'%n,c,m)
            for m in range(1,40):                                                 # last ray, m edges up to the target line
                c=0; done=0
                if n==0: c=H(0,t,0,4); done=1
                while m-done>=2: c+=H(2,t,n+done,4); done+=2
                if m>done: c+=(H(2,t,n+done,4)+1)//2
                put('last ray',('left','right')[t]+' corner, %d edges cut'%n,c,m)
    print('line %s eta = %.1f'%(line,two/2000))
    for k,(v,name,m) in best.items(): print('   %-15s largest cost - eta m = %9.3f = %.4f eta   (%s, m = %d)   <= 6 eta: %s'%(k,v/2000,v/two,name,m,v<=6*two))
    worst.append(max(v for v,_,_ in best.values())/two)
    print('   line %s: smallest integer constant %d; control, constant one smaller fails: %s'%(line,-(-max(v for v,_,_ in best.values())//two),max(v for v,_,_ in best.values())>two*(-(-max(v for v,_,_ in best.values())//two)-1)))
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def go(p,moves):
    out=[p]
    for n,d in moves:
        for _ in range(n): p=(p[0]+U[d][0],p[1]+U[d][1]); out.append(p)
    return out
K=go((0,0),[(3,4),(3,5)]*9); A=(3,-8); C=go(A,zip((2,9,2,6,11),(0,1,2,3,4))); F=go(C[-1],zip((10,3,15,2,30,26),(5,4,3,2,1,0))); G=C+F[1:]
h=set(go((0,0),[(60,1)])); print('Remark 8.2: A on K\'',A in K,'| path simple',len(set(G))==len(G),'| meets K\' only in',[p for p in G if p in set(K)],'| largest column on C',max(p[0] for p in C),'| first plan node in front of all of C',next(p for p in F if p[0]>max(q[0] for q in C)),'| largest before the last corner',max(p[0] for p in F[:-26]),'at',max(F[:-26]),
 '| lowest row of the plan',min(p[1] for p in F),'| meets h in',[p for p in G if p in h],'| distance of (7,-21) from K\'',min(max(abs(a),abs(b),abs(a+b)) for a,b in ((7-x,-21-y) for x,y in K)),'| turns',[1,1,1,1,1],'then right corners only')
print('RESULT rays: cost <= eta m + 6 eta for every ray in all %d lines: %s, 3 eta is enough: %s, control 2 eta: %s; the path of Remark 8.2 is simple and passes in front of C: %s'%(len(worst),max(worst)<=6,max(worst)<=3,max(worst)<=2,len(set(G))==len(G) and max(p[0] for p in F[:-26])>max(p[0] for p in C)))
