"""inner / leg / dead nodes / shield, own computation. Writes zones5.h for the weight program."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from g5 import *
import sys
N=range(-6,8)
def inner(o,d,t):
    c={}
    for x in patch(o,d,t):
        for e in steps(x): c[e]=c.get(e,0)+1
    return {e for e in c if c[e]==2},{e for e in c if c[e]==1}
for t in range(3):
    I,L=inner((0,0),0,t); s={};
    for x in N:
        for y in N:
            for d in range(3):
                a=len(set(coarse((x,y),d))&I); b=len(set(coarse((x,y),d))&L); ends={(x,y),add((x,y),D[d])}
                if (a or b) and not ends&{(0,0),(1,0)}: s[(x,y),d]=(a,b)
    print('step',t,'coarse edges not at O,O1: (inner,leg)',s)
    full=[all(set(coarse(o,d))|set(coarse(o,d+3))>= {f for f in I if f in {fstep(add(o,mul(D[d],m)),d,i) for m in range(-4,5) for i in range(3)}} for d in range(6)) for o in ((0,0),(1,0))]
    print('   a line through O (O1) cut one coarse edge on both sides is complete:',full)
# --- unshielded dead nodes: full patch against full patch
def zone(j):
    L=patch((0,0),0,j); EL={e for x in L for e in steps(x)}; hit=set(); tri=set()
    for x in range(-7,8):
        for y in range(-7,8):
            for d in range(6):
                for t in range(3):
                    P=patch((x,y),d,t)
                    if P&L: tri.add(((x,y),d)); hit.add(((x,y),d)); break
                    if any(e in EL for q in P for e in steps(q)): hit.add(((x,y),d))
    return hit,tri
Zt=lambda j:{(x,y) for x in range(-9,10) for y in range(-9,10) if not(x<=(-3,-2,-2)[j] or x+y<=(-3,-2,-2)[j] or y>=3 or y<=-3 or x+y>=(3,3,4)[j] or x>=(3,3,4)[j])}
for j in range(3):
    h,tr=zone(j); Z=Zt(j); bad=[(o,d) for o,d in h if o not in Z and add(o,D[d]) not in Z]
    print('step',j,'dead nodes (text)',len(Z),'live edges that share a triangle or step with the lost patch:',bad)
    # do cut coarse edges with one live end keep all steps?  a step is lost if both triangles are lost
    L=patch((0,0),0,j); lost=[]
    I,_=inner((0,0),0,j)
    for x in range(-7,8):
        for y in range(-7,8):
            for d in range(6):
                if not((x,y) in Z and add((x,y),D[d]) in Z) and set(coarse((x,y),d))&I: lost.append(((x,y),d))
    print('   coarse edges with a live end that lose a step inside the full patch:',lost)
