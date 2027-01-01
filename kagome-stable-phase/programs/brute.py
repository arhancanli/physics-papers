# second program, written separately: explicit coverings on a cylinder with c=2, chains = 1 or 3; compares with ltqo.py (n = 0, 1)
import itertools, numpy as np, resource
def run(chains,c=2):
    tri=[]                                  # triangles as cyclic (anticlockwise) triples of site names
    for h in range(chains):
        for i in range(c):
            tri.append((('x',h,(2*i-1)%(2*c)),('x',h,2*i),('y',h+1,i)))      # up: left, right, apex
            tri.append((('x',h,2*i),('y',h,i),('x',h,(2*i+1)%(2*c))))        # down: left, apex, right
    sites=sorted({s for t in tri for s in t}); at={s:[k for k,t in enumerate(tri) if s in t] for s in sites}
    legs=[('y',0,i) for i in range(c)]+[('y',chains,i) for i in range(c)]; inn=[s for s in sites if s not in legs]
    pos={s:len(sites)-1-k for k,s in enumerate(sites)}; labs=list(itertools.product(range(3),repeat=2*c)); vec={}
    for lab in labs:
        for th in (0,1): vec[lab,th]={}
        used0=[k for k,l in zip(legs,lab) if l==0]
        for side in itertools.product((0,1),repeat=len(inn)):
            use=[[] for _ in tri]
            for s,a in zip(inn,side): use[at[s][a]].append(s)
            for s in used0: use[at[s][0]].append(s)
            if any(len(u) not in (0,2) for u in use): continue
            pairs=[]
            for t,u in zip(tri,use):
                if u:
                    k=[j for j in range(3) if t[j] not in u][0]; pairs.append((t[(k+1)%3],t[(k+2)%3]))
            cut=sum(1 for h in range(chains) if at[('x',h,2*c-1)][side[inn.index(('x',h,2*c-1))]]!=2*c*h)  # used by the triangle on the left of the cut
            base=sum(((l-1)<<pos[k]) for k,l in zip(legs,lab) if l)
            for q in itertools.product((0,1),repeat=len(pairs)):
                key=base; s=1.0
                for (a,b),z in zip(pairs,q): key|=(z<<pos[a])|((1-z)<<pos[b]); s*=(1-2*z)/2**.5
                for th in (0,1):
                    d=vec[lab,th]; d[key]=d.get(key,0)+s*(-1)**(th*cut)
    h=chains//2; a,b=pos[('x',h,0)],pos[('x',h,1)]
    def act(d,O):
        r={}
        for k,v in d.items():
            za,zb=(k>>a)&1,(k>>b)&1
            if O=='SzSz': r[k]=r.get(k,0)+v*(.25 if za==zb else -.25)
            elif za!=zb: r[k]=r.get(k,0)+v/2; k2=k^(1<<a)^(1<<b); r[k2]=r.get(k2,0)-v/2
        return r
    dot=lambda u,v:sum(x*v.get(k,0) for k,x in u.items()) if len(u)<len(v) else sum(x*u.get(k,0) for k,x in v.items())
    for th in (0,1):
        for O in ('singlet','SzSz'):
            res=[]
            for p in (0,1):
                L=[l for l in labs if sum(x!=0 for x in l[:c])%2==p and any(abs(v)>1e-12 for v in vec[l,th].values())]
                W=[act(vec[l,th],O) for l in L]; A=np.array([[dot(vec[l,th],vec[m,th]) for m in L] for l in L]); B=np.array([[dot(vec[l,th],w) for w in W] for l in L])
                w,U=np.linalg.eigh(A); k=w>1e-9*w[-1]; Q=U[:,k]/np.sqrt(w[k]); e=np.linalg.eigvalsh(Q.T@(B+B.T)/2@Q); res+=[e[0],e[-1]]
            print(f"brute kagome c=2 theta={th} {O:7s} n={h}: parity 0 [{res[0]:+.9f},{res[1]:+.9f}] ; parity 1 [{res[2]:+.9f},{res[3]:+.9f}]",flush=True)
run(1); run(3); print("RESULT brute done; MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
