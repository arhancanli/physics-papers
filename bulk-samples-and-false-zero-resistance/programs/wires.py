# Start from a wire network (one wire of good metal for every pair of contacts, routed on the cell grid without touching), tune it to exact zero, then lower the contrast.
# usage: wires.py CASE MESH X0 [SEEDS]
import sys, heapq, time; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from design import *
from itertools import combinations
def route(b,x,mf,seed,rad,tries=60):
    N=np.array(b.N); rng=np.random.default_rng(seed); cen=(np.stack(np.meshgrid(*[np.arange(a) for a in N],indexing='ij'),-1)+.5)/mf; n=len(x)
    blob=[np.linalg.norm(cen[...,:len(p)]-np.array(p),axis=-1)<rad for p in x]; own=-np.ones(N,int)   # own: contact blob number
    for i in range(n): own[blob[i]]=i
    nb=[np.array(d) for d in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))]
    def grow(m):   # cells that share a vertex with m
        m=np.pad(m,1); o=m.copy()
        for a in range(3): o=o|np.roll(o,1,a)|np.roll(o,-1,a)
        return o[1:-1,1:-1,1:-1]
    near=[grow(blob[i]) for i in range(n)]; hist=np.ones(N)
    for t in range(tries):
        occ=np.zeros(N); W=[]; pairs=list(combinations(range(n),2)); rng.shuffle(pairs); bad=0
        for i,j in pairs:
            i,j=int(i),int(j); cost=hist+occ*(3+2*t)+1e-2*rng.random(N)
            for k in range(n):
                if k not in (i,j): cost[near[k]]=1e6
            dist=np.full(N,np.inf); prev={}; h=[]
            for c in map(tuple,np.argwhere(blob[i])): dist[c]=0; heapq.heappush(h,(0.,c))
            end=None
            while h:
                d,c=heapq.heappop(h)
                if d>dist[c]: continue
                if blob[j][c]: end=c; break
                for s in nb:
                    e=(c[0]+s[0],c[1]+s[1],c[2]+s[2])
                    if min(e)<0 or e[0]>=N[0] or e[1]>=N[1] or e[2]>=N[2]: continue
                    nd=d+(0 if blob[i][e] or blob[j][e] else cost[e])
                    if nd<dist[e]: dist[e]=nd; prev[e]=c; heapq.heappush(h,(nd,e))
            m=np.zeros(N,bool); c=end
            while c in prev and not blob[i][c]:
                if not blob[j][c]: m[c]=True
                c=prev[c]
            W.append((i,j,m)); g=grow(m)&~near[i]&~near[j]; bad+=(m&(occ>0)).sum(); occ+=g
        over=sum(m.astype(int) for _,_,m in W)
        if bad==0: return W,blob
        hist+=.5*(occ>1)+1.*(over>1)
    return None,bad
if __name__=="__main__":
    case,mf,X0=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); seeds=int(sys.argv[4]) if len(sys.argv)>4 else 3; rad=float(sys.argv[5]) if len(sys.argv)>5 else 2.3
    b,S,pr,Z=setup(case,mf,1); pos=CASES[case][1] if case in CASES else [(0,0),(1,0),(1,1),(0,1)]; s=1/(2*np.pi); best=None
    for seed in range(seeds):
        t=time.time(); W,blob=route(b,pos,mf,seed,rad/mf)
        if W is None: print(case,"mesh",mf,"seed",seed,"routing leaves",blob,"conflicts, %.0f s"%(time.time()-t),flush=True); continue
        x=np.full(b.nb,X0); wid=-np.ones(b.nb,int)
        for bl in blob: x[bl.ravel()]=0
        for k,(i,j,m) in enumerate(W): wid[m.ravel()]=k
        y=np.ones(len(W))*1.; r=None   # y: log-resistivity of each wire; tune to the star condition by Gauss-Newton
        for it in range(60):
            x[wid>=0]=y[wid[wid>=0]]; G,J=b.gj(x,S,pr); r=Z@G/s; Jw=np.stack([(Z@J/s)[:,wid==k].sum(1) for k in range(len(W))],1)
            if abs(r).max()<1e-12: break
            dy=np.linalg.lstsq(Jw,-r,rcond=1e-10)[0]; y=y+dy*min(1,1/abs(dy).max()); y=y-min(0,y.min())
        x[wid>=0]=y[wid[wid>=0]]; cells=(wid>=0).sum(); print("%s mesh %d seed %d wires %d cells %d: after tuning largest misfit %.1e, wire log-resistivity %.2f to %.2f, matrix %.1f, %.0f s"%(case,mf,seed,len(W),cells,abs(r).max(),y.min(),y.max(),X0,time.time()-t),flush=True)
        x=np.clip(x-x.min(),0,X0); x,r=optimise(b,S,pr,Z,x,G0s=s,D=.5,its=40,mu=50.,wt=.02,newton=0); q0=abs(r).max()   # close the rest, contrast almost free
        x,r=optimise(b,S,pr,Z,x,G0s=s,D=.5,its=40,mu=30.); x-=x.min(); G,_=b.gj(x,S,pr); w=readings(G,pr,case); u=readings(b.gj(np.zeros(b.nb),S,pr)[0],pr,case)
        print("   misfit before lowering %.1e;"%q0," lowered: C=%.2f largest reading %.1e (uniform %.3f) at min %.2f at max %.2f, %.0f s, %.0f MB"%(np.exp(x.max()),abs(w).max(),abs(u).max(),(x<.02).mean(),(x>x.max()-.02).mean(),time.time()-t,peak()),flush=True)
        if abs(w).max()<1e-8 and (best is None or x.max()<best): best=x.max(); np.savetxt(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+"/patterns/design_%s_%d_1_0.txt"%(case,mf),x,fmt="%.7f")
