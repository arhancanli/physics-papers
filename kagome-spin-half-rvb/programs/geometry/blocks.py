"""Theorem version 3, exact (integers): (1) legs and open bonds of the windows of all blocks; (2) which cut coarse edges a block sees; (3) dead nodes of a block; (4) closing on K' and start on K' (R16): no step of K' has both triangles in the lost cell; control."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from geo import *; import itertools
sh=lambda P,j:{(a+j,b) for a,b in P}; st=lambda t:frozenset(((t,0),(t+1,0))); ln=lambda o,d,a,b:{frozenset((add(o,mul(D[d%6],t)),add(o,mul(D[d%6],t+1)))) for t in range(a,b)}
def comp(T,start,cut):
    own={}
    for t in T:
        for e in itertools.combinations(t,2): own.setdefault(frozenset(e),[]).append(t)
    C=set(own[start][:1]); q=list(C)
    while q:
        t=q.pop()
        for e in itertools.combinations(t,2):
            e=frozenset(e)
            if e not in cut and len(own[e])==2:
                for u in own[e]:
                    if u not in C: C.add(u); q.append(u)
    return C,own
def win(kind,block):          # steps counted from the corner P=(0,0); S: all steps behind are cut
    P=set().union(*[sh(QS,j) for j in block]); T=TR(P); j=block[0]; back=ln((0,0),0,-9 if kind=='S' else 0,j); cut=back|({'S':set(),'T':ln((0,0),2,0,3)|ln((0,0),5,0,3),'W':ln((0,0),1,0,3)|ln((0,0),5,0,3)}[kind]); C,own=comp(T,st(j),cut)
    legs=[e for t in C for e in map(frozenset,itertools.combinations(t,2)) if len(own[e])==1 and e not in cut]; bonds=[i for i in range(j,j+9) if len(own.get(st(i),[]))==2]; assert all(set(own[st(i)])<=C for i in block); return len(legs),len(bonds),len(C)
print('(1) legs, open bonds, triangles'); W={(k,b):win(k,b) for k,b in [('S',(0,)),('T',(0,)),('T',(1,)),('T',(2,)),('W',(0,)),('W',(1,)),('W',(2,)),('S',(0,1)),('T',(2,3)),('W',(2,3))]}
print('   ',{k+str(b):v for (k,b),v in W.items()}); T3=win('T',(2,3)); own_leg=[]
def win3(kind):                # single step 3 in the union patch of the steps 2 and 3
    P=sh(QS,2)|sh(QS,3); T=TR(P); cut=ln((0,0),0,0,3)|ln((0,0),2 if kind=='T' else 1,0,3)|ln((0,0),5,0,3); C,own=comp(T,st(3),cut); C2,_=comp(T,st(2),ln((0,0),0,0,2)|ln((0,0),2 if kind=='T' else 1,0,3)|ln((0,0),5,0,3)); legs=[e for t in C for e in map(frozenset,itertools.combinations(t,2)) if len(own[e])==1 and e not in cut]; return len(legs),sum(len(own.get(st(i),[]))==2 for i in range(3,12)),C==C2
print('    single step 3 behind a corner (T_3, W_3): legs, open bonds, same lost cell as the pair {2,3}:',win3('T'),win3('W'))
Bs=[(0,),(1,),(2,),(0,1),(1,2),(2,3)]; R=range(-4,6); print('(2) coarse edges seen that do not end at a node of the ray touched by the block')
for b in Bs:
    I=inner(set().union(*[sh(QS,j) for j in b])); ends={(0,0),(1,0)}|({(2,0)} if max(b)>2 else set()); bad=[(x,y,d) for x in R for y in R for d in range(3) if not {(x,y),add((x,y),D[d])}&ends and any(frozenset((coarse((x,y),d)[t],coarse((x,y),d)[t+1])) in I for t in range(3))]; print('   ',b,bad)
print('(3) dead nodes (legs counted)'); Zs={}; pats={(x,y,d):[place(ES,add(mul((x,y),3),mul(D[d],t)),d) for t in range(3)] for x in range(-6,8) for y in range(-6,7) for d in range(6)}
forms=[lambda p:p[0],lambda p:-p[0],lambda p:p[1],lambda p:-p[1],lambda p:p[0]+p[1],lambda p:-p[0]-p[1]]
for b in Bs:
    L=edges_of(TR(set().union(*[sh(QS,j) for j in b]))); hit=[((x,y),d) for (x,y,d),v in pats.items() if any(p&L for p in v)]; H=[max(min(f(o),f(add(o,D[d]))) for o,d in hit) for f in forms]; Z={(x,y) for x in range(-9,10) for y in range(-9,10) if all(f((x,y))<=h for f,h in zip(forms,H))}; assert all(o in Z or add(o,D[d]) in Z for o,d in hit); Zs[b]=Z
    I=inner(set().union(*[sh(QS,j) for j in b])); lose=[(o,d) for o in [(x,y) for x in range(-6,7) for y in range(-6,7)] if o not in Z for d in range(6) if any(frozenset((coarse(o,d)[t],coarse(o,d)[t+1])) in I for t in range(3))]; print('   ',b,len(Z),'cut coarse edges at live nodes that lose a step:',lose)
s1={(x+1,y) for x,y in Zs[(0,)]}; print('    {0,1}=Z0',Zs[(0,1)]==Zs[(0,)],' {1,2}=Z2',Zs[(1,2)]==Zs[(2,)],' {2,0\'}=Z2',Zs[(2,3)]==Zs[(2,)],' Z0+u0=Z2',s1==Zs[(2,)])
print('(4) K\' at the end O_1 (closing) or at the start O, all shapes: 3 steps in each of two directions k+1|k+2 (up) and k+4|k+5 (down), corner possible after 3 steps'); n=bad=0
for where,node in (('closing',(3,0)),('start',(0,0))):
    for k in range(6):
        for up in itertools.product((k+1,k+2),repeat=2):
            for dn in itertools.product((k+4,k+5),repeat=2):
                K=set()
                for ds in (up,dn):
                    q=node
                    for d in ds: K|=ln(q,d,0,3); q=add(q,mul(D[d%6],3))
                back=ln((0,0),0,-9,3) if where=='closing' else ln((0,0),0,0,3)
                if K&back: continue
                for j in range(3):
                    T=TR(sh(QS,j)); cut=K|ln((0,0),0,-9 if where=='closing' else 0,j); C,own=comp(T,st(j),cut); n+=1; bad+=any(len(own.get(e,[]))==2 and set(own[e])<=C for e in K)
c=0
for d in (1,2,4,5):
    for j in range(3): T=TR(sh(QS,j)); K=ln((3,0),d,0,3); C,own=comp(T,st(j),K|ln((0,0),0,-9,j)); c+=any(len(own.get(e,[]))==2 and set(own[e])<=C for e in K)
print('    windows',n,', steps of K\' with both triangles in the lost cell:',bad,'| control: K\' ends at O_1:',c,'of 12'); print('RESULT blocks',n>0 and bad==0 and c>0)
