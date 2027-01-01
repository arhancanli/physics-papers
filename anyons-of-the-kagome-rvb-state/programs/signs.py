"""Exact exchange signs of defects in the kagome resonating state, by linear algebra over F2.
Hexagons = points of Z^2, sites = steps (p,d), d=0,1,2, u0=(1,0), u1=(0,1), u2=(-1,1).  Variable of a site: 1 if it
is used in the triangle LEFT of the step (0: right).  An unpaired site has no variable.  In every triangle the number of
uses is even (one affine constraint).  Coverings = solutions; a vector  sum_D (-1)^{s(D)} |D>  is an affine function s
modulo the constraints.  A hop is the LOCAL operator V_Q^{new}(V_Q^{old})^{-1}: s = sigma_old + g with g a function of
what is outside Q and of the labels of Q only (solved exactly; REFUSED if impossible), then s' = sigma_new + g."""
U=[(1,0),(0,1),(-1,1)]
add=lambda p,q:(p[0]+q[0],p[1]+q[1]); neg=lambda p:(-p[0],-p[1]); sub=lambda p,q:(p[0]-q[0],p[1]-q[1])
def nrm(p): x,y=p; return max(abs(x),abs(y),abs(x+y))
def left(p,d):  return [('U',p),('D',p),('U',sub(p,U[0]))][d]
def right(p,d): return [('D',sub(p,U[2])),('U',p),('D',p)][d]
def tri_sites(t):
    k,p=t
    return [(p,0),(add(p,U[0]),2),(p,1)] if k=='U' else [(p,1),(add(p,U[2]),0),(p,2)]
def tri_pts(t):
    k,p=t
    return [p,add(p,U[0]),add(p,U[1])] if k=='U' else [p,add(p,U[1]),add(p,U[2])]
def region(inside,N):
    T=set()
    for x in range(-N-2,N+3):
        for y in range(-N-2,N+3):
            for k in 'UD':
                if all(inside(q) for q in tri_pts((k,(x,y)))): T.add((k,(x,y)))
    return T
class Patch:
    def __init__(s,N):
        s.T=region(lambda p:nrm(p)<=N,N); S=set(x for t in s.T for x in tri_sites(t))
        s.idx={x:i+1 for i,x in enumerate(sorted(S))}; s.N=N      # bit 0 = constant
    def use(s,site,t,unp):                                   # affine function "site used in triangle t"
        if site in unp: return 0
        return (1<<s.idx[site])|(0 if left(*site)==t else 1)
    def constraints(s,unp,T=None):
        out=[]
        for t in (T or s.T):
            v=0
            for x in tri_sites(t): v^=s.use(x,t,unp)
            out.append(v)
        return out
    def sigma(s,path,unp):                                   # number of uses on the left of the path
        v=0
        for a,b in zip(path,path[1:]):
            d=sub(b,a)
            if d in U: site=(a,U.index(d)); v^=s.use(site,left(*site),unp)
            else: site=(b,U.index(neg(d))); v^=s.use(site,right(*site),unp)
        return v
def red(r,B,key):
    while r:
        k=key(r)
        if k not in B: return r
        r^=B[k]
    return 0
def reduce_basis(rows,key):
    B={}
    for r in rows:
        r=red(r,B,key)
        if r: B[key(r)]=r
    return B
def is_const(f,cons):
    hb=lambda r:r.bit_length(); r=red(f,reduce_basis(cons,hb),hb)
    return r if r in(0,1) else None
def hop(P,s,Q,old_unp,new_unp,old_path,new_path):
    """apply V_Q[new](V_Q[old])^{-1}; old_unp/new_unp: all unpaired sites before and after"""
    TS={}
    for t in Q:
        for x in tri_sites(t): TS[x]=TS.get(x,0)+1
    inner=0
    for x,c in TS.items():
        if c==2 and x not in old_unp: inner|=1<<P.idx[x]
    f=s^P.sigma(old_path,old_unp)
    hb=lambda r:(r&inner).bit_length()
    B={}
    for r in P.constraints(old_unp,Q):
        while r&inner:
            k=hb(r)
            if k in B: r^=B[k]
            else: B[k]=r; break
    while f&inner:
        k=hb(f)
        if k not in B: raise ValueError('REFUSED: not in the domain of this local operator')
        f^=B[k]
    return f^P.sigma(new_path,new_unp)
def line(a,d,n):
    o=[a]
    for _ in range(n): o.append(add(o[-1],d))
    return o
def tube(seg,r): return lambda p:min(nrm(sub(p,q)) for q in seg)<=r
ARMS=[U[0],U[2],neg(U[1])]; LA=6; N=13
P=Patch(N)
def exchange(kind,ES=1,flip=False):
    """two particles at the ends of arms 0 and 1: X = exchange through the junction, Y = same six hops, no exchange"""
    sp='s' in kind; vi='v' in kind; O=(0,0); site=lambda f:(f,ES)
    end=[line(O,a,LA)[-1] for a in ARMS]
    Qs=[region(tube(line(O,a,LA),2),N) for a in ARMS]
    ref=[line(O,neg(ARMS[i]),2) for i in range(3)]
    def apply(s,pos,i,direction,who):
        O_=site(pos[1-who]); a,b=(end[i],O) if direction=='in' else (O,end[i])
        assert pos[who]==a
        pa=line(O,ARMS[i],LA)[::-1]+ref[i][1:]; pb=ref[i]
        old,new=(pa,pb) if direction=='in' else (pb,pa)
        uo={site(a),O_} if sp else set(); un={site(b),O_} if sp else set()
        s2=hop(P,s,Qs[i],uo,un,old if vi else [O],new if vi else [O])
        pos=list(pos); pos[who]=b
        return s2,pos
    def run(prog):
        pos=[end[0],end[1]]; unp={site(p) for p in pos} if sp else set(); s=0
        if vi:
            for p,a in zip(pos,ARMS): s^=P.sigma(line(p,a,N-LA),unp)
        for i,dr,w in prog: s,pos=apply(s,pos,i,dr,w)
        return s,pos
    X=[(0,'in',0),(2,'out',0),(1,'in',1),(0,'out',1),(2,'in',0),(1,'out',0)]
    Y=[(0,'in',0),(0,'out',0),(1,'in',1),(2,'out',1),(2,'in',1),(1,'out',1)]
    sx,px=run(X); sy,py=run(Y); assert sorted(px)==sorted(py)
    unp={site(p) for p in px} if sp else set()
    c=is_const(sx^sy,P.constraints(unp)); return None if c is None else (-1)**c
def loop(where,reverse=False):
    """a vison goes once round the centre; where = position of an unpaired spin or None"""
    D=[U[0],U[1],U[2],neg(U[0]),neg(U[1]),neg(U[2])]; C=[tuple(LA*c for c in d) for d in D]
    unp={(where,1)} if where else set(); l0=line(C[0],U[0],N-LA)
    s=P.sigma(l0,unp)
    for k in (range(6) if not reverse else range(5,-1,-1)):
        a,b=(C[k],C[(k+1)%6]) if not reverse else (C[(k+1)%6],C[k])
        d=tuple((b[i]-a[i])//LA for i in (0,1)); seg=line(a,d,LA); Q=region(tube(seg,2),N); rp=line(a,neg(d),2)
        s=hop(P,s,Q,unp,unp,rp,seg[::-1]+rp[1:])
    c=is_const(s^P.sigma(l0,unp),P.constraints(unp)); return None if c is None else (-1)**c
if __name__=='__main__':
    import resource
    for ES in (0,1,2): print('unpaired step direction',ES,': exchange phase',{k:exchange(k,ES) for k in ('s','v','sv')})
    for rv in (False,True):
        a=loop(None,rv); b=loop((0,0),rv); c=loop((0,11),rv)
        print('vison loop, clockwise:' if rv else 'vison loop, anticlockwise:','empty',a,'| spin inside: ratio',a*b,'| CONTROL spin outside: ratio',a*c)
    Q=region(tube(line((0,0),U[0],LA),2),N); r=line((0,0),neg(U[0]),2); r2=line((LA,0),neg(U[0]),LA+2)
    for name,st in (('hop of a vison, state without vison',0),('hop of a vison, state with one free sign',1<<P.idx[((3,0),0)])):
        try: hop(P,st,Q,set(),set(),r,r2); print('CONTROL',name,': NOT refused')
        except ValueError as e: print('CONTROL',name,':',e)
    print('sites',len(P.idx),'triangles',len(P.T),'peak MB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
