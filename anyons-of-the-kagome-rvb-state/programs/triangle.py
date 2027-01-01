"""Three-hop formula (Proposition 6.5 of the paper): (exchange of two charges by h13 h21 h32) / (one charge carried round by h13 h32 h21)."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from signs import *
D6=[U[0],U[1],U[2],neg(U[0]),neg(U[1]),neg(U[2])]; C=[tuple(LA*c for c in d) for d in D6]
PT=[C[0],C[2],C[4]]; RAD=[D6[0],D6[2],D6[4]]
def arc(j,i):                                     # path of hexagons from PT[j] to PT[i], over the corner between them
    a=2*j; b=2*i; m=(a+1)%6 if (a+2)%6==b else (b+1)%6
    step=lambda p,q:tuple((q[k]-p[k])//LA for k in (0,1))
    return line(C[a],step(C[a],C[m]),LA)+line(C[m],step(C[m],C[b]),LA)[1:]
def run(kind,start,hops,ES):
    sp,vi='s' in kind,'v' in kind; site=lambda i:(PT[i],ES); pos=list(start)
    U0=set(site(i) for i in pos) if sp else set(); s=0
    if vi:
        for i in pos: s^=P.sigma(line(PT[i],RAD[i],N-LA),U0)
    s0=s; un=U0
    for i,j in hops:                              # the charge at j goes to i
        k=pos.index(j); rest={site(x) for x in pos if x!=j} if sp else set()
        g=arc(j,i); Q=region(tube(g,2),N); ref=line(PT[j],RAD[j],2)
        uo=rest|({site(j)} if sp else set()); un=rest|({site(i)} if sp else set())
        s=hop(P,s,Q,uo,un,ref if vi else [(0,0)],g[::-1]+ref[1:] if vi else [(0,0)]); pos[k]=i
    assert sorted(pos)==sorted(start)
    c=is_const(s^s0,P.constraints(un)); return None if c is None else (-1)**c
if __name__=='__main__':
    for ES in (0,1,2):
        print('step',ES,{k:(run(k,[0,1],[(2,1),(1,0),(0,2)],ES),run(k,[0],[(1,0),(2,1),(0,2)],ES)) for k in ('s','v','sv')},'(two charges, one charge)')
