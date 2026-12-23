"""Controls for one of the two programs.  Statements that are true must be accepted, statements that are false must be refused.
usage: controls.py p1_float|p2_interval OUT.log"""
import sys, os, io, json, time, contextlib, importlib.util
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); name,out=sys.argv[1:3]
def load(n): s=importlib.util.spec_from_file_location(n,os.path.join(H,n+'.py')); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
P=load(name); As=load(name[:2]+'_assemble'); f=open(out,'w'); bad=0
def say(*a): print(*a,file=f,flush=True)
c=lambda cl,a,b,n,Kp,g=0.,flow='abc': dict(kind='cover',cls=cl,Ra=a,Rb=b,g=g,n=n,Kp=Kp,flow=flow,depth=1)
TESTS=[ # (text, statement, must be accepted)
 ("planar flow (sin z, cos z, 0), no symmetry reduction, Rm 4: no growing mode",c('all',4.,4.,0,16,flow='planar'),True),
 ("planar flow, Rm 8.5: no growing mode",c('all',8.5,8.5,0,16,flow='planar'),True),
 ("planar flow, Rm 4: two growing modes",c('all',4.,4.,2,16,flow='planar'),False),
 ("planar flow, Rm 8.5: one growing mode",c('all',8.5,8.5,1,16,flow='planar'),False),
 ("planar flow, Rm 8.5: two growing modes",c('all',8.5,8.5,2,16,flow='planar'),False),
 ("reversed ABC flow, class II, Rm 8.9: no growing mode",c('II',8.9,8.9,0,100,flow='reversed'),True),
 ("reversed ABC flow, class II, Rm 8.97: two growing modes",c('II',8.97,8.97,2,100,flow='reversed'),True),
 ("class I, Rm 12: all rates below -0.0833 (the largest is exactly -1/12)",c('I',12.,12.,0,64,g=-.0833),True),
 ("class I, Rm 12: all rates below -0.0834",c('I',12.,12.,0,64,g=-.0834),False),
 ("class II, whole interval [8.9, 8.97] around R1: no growing mode",c('II',8.9,8.97,0,100),False),
 ("class II, [8.9, 8.97]: two growing modes",c('II',8.9,8.97,2,100),False),
 ("class II, [17.5, 17.61] around R2: no growing mode",c('II',17.5,17.61,0,121),False),
 ("class II, [17.5, 17.61]: two growing modes",c('II',17.5,17.61,2,121),False),
 ("window moved down: two growing modes on [8.92, 8.93]",c('II',8.92,8.93,2,144),False),
 ("window moved up: no growing mode on [8.94, 8.95]",c('II',8.94,8.95,0,144),False),
 ("class II, [12, 13.6]: all growth rates below 0.005",c('II',12.,13.6,0,81,g=.005),False),
 ("class IV, Rm 8: no real eigenvalue in [-0.18, -0.165] (there is one near -0.17)",dict(kind='nonreal',cls='IV',e1=.1249,e2=.1251,g1=-.18,g2=-.165,Kp=64,depth=1),False)]
say("START controls",name,time.ctime())
for text,r,want in TESTS:
    t=time.time(); L=P.one(r); got=all(x[0] for x in L); good=got==want; bad+=not good
    say("ok " if good else "BAD","|",text,"| must be","accepted" if want else "refused","| was","accepted" if got else "refused, found "+str([x[1][0] if isinstance(x[1],tuple) else x[1] for x in L]),"| %.1fs"%(time.time()-t))
R=[json.loads(l) for l in open(H+'/statements/ends.jsonl')]; M=[m for m in R if m['kind']=='mono']; S=[r for r in R if r['kind']!='mono']; T=[]
T.append(("crossing lemma, both ends, complete lists",all(As.crossing(S,m)[0] for m in M),True))
q=lambda x: Fr(repr(x))
def hole(r,m):
    """exact: a point of the open disc in the interior of the rectangle r, or None if r does not meet the open disc"""
    mid=(1/q(m['Ra'])+1/q(m['Rb']))/2; e1,e2,h1,h2=(q(r[k]) for k in ('e1','e2','h1','h2')); x,y=min(max(mid,e1),e2),h1; t=Fr(1,2)
    if (x-mid)**2+y*y>=q(m['rho'])**2: return None
    while True:
        p=(x+t*((e1+e2)/2-x),y+t*((h1+h2)/2-y))
        if (p[0]-mid)**2+p[1]**2<q(m['rho'])**2: return p
        t/=2
inside=lambda s,p: q(s['e1'])<=p[0]<=q(s['e2']) and q(s['h1'])<=p[1]<=q(s['h2'])
H_=[(m,r['g'],hole(r,m)) for m in M for r in S if r['kind']=='rectc' and r['g'] in (m['g1'],m['g2'])]; H_=[x for x in H_ if x[2]]
T.append(("crossing lemma with a hole in the cover: all rectangles over one point of the disc removed, %d such points"%len(H_),any(As.crossing([s for s in S if not (s['kind']=='rectc' and s['g']==g and inside(s,p))],m)[0] for m,g,p in H_),False))
T.append(("crossing lemma without the test for non-real eigenvalues",any(As.crossing([s for s in S if s['kind']!='nonreal'],m)[0] for m in M),False))
T.append(("crossing lemma for the longer interval [8.87, 9.18]",As.crossing(S,dict(M[0],Jb=9.18))[0],False))
ALL=S+[json.loads(l) for x in ('others','II','points','middle') for l in open(H+'/statements/'+x+'.jsonl')]
def full(A):
    with contextlib.redirect_stdout(io.StringIO()): return bool(As.theorem(A,M))
def without(keys): return any(full([s for s in ALL if s not in [k]]) for k in keys)
pts=[s for s in ALL if s['kind']=='cover' and s['Ra']==s['Rb']]; tab=[s for s in pts if s['g']!=0]; dig=[s for s in pts if s['g']==0]; mid=[s for s in ALL if s['kind']!='rectc' and s.get('g',s.get('g2'))==.02 and s not in pts]
assert (len(ALL),len(tab),len(dig),len(mid))==(206,18,4,14)
T.append(("assembly of the theorem from the complete list of 206 statements",full(ALL),True))
T.append(("assembly without one of the 18 counts of Table 1 (18 cases)",without(tab),False))
T.append(("assembly without any count of Table 1 away from the ends, and without both counts for Rm 12",any(full([s for s in ALL if not (s in tab and s['Ra'] in R)]) for R in ((9.,10.,12.,15.,17.),(12.,))),False))
T.append(("assembly without one of the 4 counts that locate R1 and R2 (4 cases)",without(dig),False))
T.append(("assembly without one of the 14 statements for the middle of the window (14 cases)",without(mid),False))
for text,got,want in T: good=got==want; bad+=not good; say("ok " if good else "BAD","|",text,"| must be","accepted" if want else "refused","| was","accepted" if got else "refused")
say("RESULT controls",name,"ALL AS EXPECTED" if not bad else "%d UNEXPECTED"%bad,time.ctime()); sys.exit(bad>0)
