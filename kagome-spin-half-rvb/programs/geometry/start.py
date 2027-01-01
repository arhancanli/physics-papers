# The first edge of a new plan that starts at a dead node of the chain C: do its three windows meet the lost cell?  Written from Sections 2.3, 6 and 7 of the paper only.
# Lists every piece of C with up to K coarse edges before the front O (lost edge O -> O+u_0, lost step j), every start by 60 or 120 degrees to the left, and builds the windows triangle by triangle.
# usage: start.py K.   Controls: the last claim of Lemma 7.3 dropped; the same claim with the exemption "the node between lies on C".
import sys,resource,random
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; u=lambda d:U[d%6]; add=lambda p,q:(p[0]+q[0],p[1]+q[1])
def rot(p,d):
    for _ in range(d%6): p=(-p[1],p[0]+p[1])
    return p
PTS=[(x,0) for x in range(-1,3)]+[(x,1) for x in range(-2,3)]+[(x,2) for x in range(-2,2)]+[(x,-1) for x in range(-1,4)]+[(x,-2) for x in range(0,4)]
tri=lambda p,d:frozenset((p,add(p,u(d)),add(p,u(d+1))))
def sides(t): a,b,c=sorted(t); return (a,b),(a,c),(b,c)
step=lambda p,d:tuple(sorted((p,add(p,u(d)))))
memo={}
def patch(p,d):
    d%=6; k=(p,d)
    if k not in memo:
        T=[tri(add(p,rot(q,d)),e) for q in PTS for e in range(6)]; T=set(T); at={}
        for t in T:
            for s in sides(t): at.setdefault(s,[]).append(t)
        memo[k]=(T,at)
    return memo[k]
def window(p,d,M):
    T,at=patch(p,d); t0=tri(p,d); X={t0}; st=[t0]
    while st:
        t=st.pop()
        for s in sides(t):
            if s in M: continue
            for v in at[s]:
                if v not in X: X.add(v); st.append(v)
    return X
legs=lambda X,M:[s for s in {s for t in X for s in sides(t)} if s not in M and sum(s in sides(t) for t in X)==1]
T3=lambda p:(3*p[0],3*p[1])
def coarse(p,d): q=T3(p); return [step((q[0]+i*u(d)[0],q[1]+i*u(d)[1]),d) for i in range(3)]
A=(-3,-2,-2); B=(3,3,4)
Z=[{(x,y) for x in range(-6,7) for y in range(-6,7) if not(x<=A[j] or x+y<=A[j] or abs(y)>=3 or x+y>=B[j] or x>=B[j])} for j in range(3)]
def sanity():
    line=lambda P,d,n:[step((P[0]+i*u(d)[0],P[1]+i*u(d)[1]),d) for i in range(n)]
    o=(0,0); r=[len(patch(o,0)[0])]; M=set(line((-4,0),0,4)); r.append(len(legs(window(o,0,M),M)))
    for a in (2,1):
        for j in range(3): P=(-j,0); M=set(line(P,0,j)+line(P,a,3)+line(P,5,3)); r.append(len(legs(window(o,0,M),M)))
    return r+[len(z) for z in Z]
def chains(K):
    # backwards from O; yields nodes P[0..k] (P[k]=O) and directions; last edge direction D: 0 straight on, 1 right corner, -1,-2 left corner at O
    def go(P,Ds,lastright):
        if Ds: yield P[::-1],Ds[::-1]
        if len(Ds)==K: return
        nx=Ds[-1] if Ds else 0
        for t in (-1,0,1,2):
            e=nx-t
            if t==-1 and lastright==1 and Ds: continue
            q=add(P[-1],u(e+3))
            if q in P or q==(1,0): continue
            yield from go(P+[q],Ds+[e],1 if t==-1 else 0 if t==0 else 2)
    yield from go([(0,0)],[],0)
def run(K):
    cnt=dict(starts=0,left_reached=0,cells=0,corner_bad=0); cex=[None]; res={k:[0,0] for k in ('claim','exempt','lean','none')}; ex={}
    for P,Ds in chains(K):
        o=len(P)-1; on=set(P); D2=Ds+[0]; E=[add(P[i],u(Ds[i-1])) for i in range(1,o+1) if D2[i]!=D2[i-1]]
        if len(set(E))<len(E) or any(t in on or t==(1,0) for t in E): continue
        M=set()
        for i in range(o): M.update(coarse(P[i],Ds[i]))
        for i in range(1,o+1):
            if D2[i]!=D2[i-1]: M.update(coarse(P[i],Ds[i-1]))
        # the ray of the lost edge: began at a right corner m edges before O?
        m=0
        while m<o and Ds[o-1-m]==0: m+=1
        right=m<o and Ds[o-1-m]==1
        for j in range(3):
            dead={z for z in Z[j] if not(right and z[0]<=-1-m)}
            reach=set(); st=[(0,0)]
            while st:
                q=st.pop()
                for d in range(6):
                    v=add(q,u(d))
                    if v in dead and v not in reach and v!=(0,0):
                        reach.add(v)
                        if v not in on: st.append(v)
            e=coarse((0,0),0); M1=M|set(e[:j]); X=window((j,0),0,M1); inner={s for s in M1 if sum(s in sides(t) for t in X)==2}; M2=M1-inner
            XS={s for t in X for s in sides(t)}-M2
            # corner statement: every coarse triangle with a triangle of the cell, or with a triangle that has an uncut step in common with it, has its corners on C, at O_1, at ends of older lines or at reached nodes
            cnt['cells']+=1; okn=on|reach|set(E)|{(1,0)}
            for t in X|{v for s_ in XS for v in [frozenset((s_[0],s_[1],z)) for z in ({add(s_[0],u(a)) for a in range(6)}&{add(s_[1],u(a)) for a in range(6)})]}:
                gx=sum(q[0] for q in t); gy=sum(q[1] for q in t)       # three times the centre; the coarse triangle has corners 3k
                kx,ky=gx//9,gy//9; rx,ry=gx-9*kx,gy-9*ky
                cs=[(kx,ky),(kx+1,ky),(kx,ky+1)] if rx+ry<9 else [(kx+1,ky),(kx,ky+1),(kx+1,ky+1)]
                if not all(q in okn for q in cs):
                    cnt['corner_bad']+=1; cex[0]=cex[0] or (P,Ds,'j',j,cs,[q for q in cs if q not in okn]); break
            for i in range(1,o):
                c=Ds[i-1]; y=P[i]
                if y not in Z[j]: continue
                for v in (1,2):
                    if D2[i]>=c+v or D2[i]>c: continue          # inside a ray or at a right corner, start to the left of C
                    F=add(y,u(c+v)); mid=add(y,u(c+1)); lft=add(y,u(c+2))
                    if F in on or F in E or F in reach or F==(1,0): continue
                    if v==1 and lft in reach: cnt['left_reached']+=1; continue
                    cnt['starts']+=1; M3=set(M2); hit=False
                    for t in range(3):
                        q=T3(y); p=(q[0]+t*u(c+v)[0],q[1]+t*u(c+v)[1]); W=window(p,(c+v)%6,M3)
                        if W&X or any(s in XS for w in W for s in sides(w)): hit=True; break
                        M3.add(step(p,c+v))
                    r=mid in reach
                    ok=dict(claim=not(v==2 and r),exempt=not(v==2 and r and mid not in on),lean=not(v==2 and r and (i+1==o or mid not in on)),none=True)
                    for k in ok:
                        if ok[k]:
                            res[k][0]+=1; res[k][1]+=hit
                            if hit and k not in ex: ex[k]=(P,Ds,'j',j,'start',y,'by',60*v)
    return cnt,res,ex,cex[0]
def row(rng,N,wall=True):
    # g=0: chain and plan from A=(0,0), first direction 0, directions >= 0, x>0 behind A (nothing behind A, Sigma_0 in the way): never below the row of A. Control: without the wall
    bad=0
    for _ in range(N):
        P=(0,0); occ={P}; d=0; lr=9; tg=(rng.randint(1,12),-rng.randint(1,4)) if wall else (-rng.randint(1,5),-3)
        for k in range(rng.randint(5,80)):
            q=add(P,u(d))
            if q in occ or (wall and q[0]<=0): break
            occ.add(q); P=q
            if q[1]<0: bad+=1; break
            c=[]
            for t in (-1,0,1,2):
                if d+t<0 or (t==-1 and lr<2): continue
                z=add(q,u(d+t))
                if z in occ or (wall and z[0]<=0): continue
                c.append((max(abs(z[0]-tg[0]),abs(z[1]-tg[1]),abs(z[0]+z[1]-tg[0]-tg[1]))+4*rng.random(),t))
            if not c: break
            c.sort(); t=c[0][1] if rng.random()<.7 else rng.choice(c)[1]; lr=1 if t==-1 else lr+1; d+=t
    return bad
K=int(sys.argv[1]) if len(sys.argv)>1 else 5
s=sanity(); print('patch, legs of S, T_0, T_1, T_2, W_0, W_1, W_2, dead nodes:',s,flush=True); assert s==[62,20,11,13,15,8,10,12,19,14,19]
cnt,res,ex,cb=run(K)
print('pieces of C with up to',K,'edges:',cnt,cb or '')
print('RESULT start, last claim of Lemma 7.3 (no exemption): starts',res['claim'][0],'touched',res['claim'][1],ex.get('claim',''))
print('RESULT start, as in Lean (exemption only for starts not directly before the front): starts',res['lean'][0],'touched',res['lean'][1],ex.get('lean',''))
print('CONTROL start, exemption whenever the node between lies on C: starts',res['exempt'][0],'touched',res['exempt'][1],ex.get('exempt',''))
print('CONTROL start, claim dropped: starts',res['none'][0],'touched',res['none'][1],'(must be > 0)',ex.get('none',''))
rng=random.Random(7); print('RESULT row of A: steps below it',row(rng,60000),'| CONTROL without the base path',row(rng,60000,False),'(must be > 0)')
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
