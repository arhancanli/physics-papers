"""Program 1, last step: puts the accepted statements together in exact rational arithmetic (cover of every interval, cover of the two discs,
crossing lemma).   usage: p1_assemble.py LOGDIR     prints the theorem that follows; exit status 1 if anything is missing"""
import sys, json, glob, os
from fractions import Fraction as Fr
q=lambda x: Fr(str(x)); HERE=os.path.dirname(os.path.abspath(__file__))
def load(logdir,prog='p1_float'):
    P=[]
    for f in sorted(glob.glob(logdir+'/'+prog+'_*of*.log')):
        for l in open(f):
            try: d=json.loads(l)
            except ValueError: continue
            if d.get('accepted') is True and 'statement' in d: P.append(d['statement'])
    return P
def disc(R,c,rho):
    """the closed upper half disc |eta-c|<=rho lies in the union of the rectangles: column by column"""
    xs=sorted({v for r in R for v in (r[0],r[1])}|{c-rho,c+rho,c}); xs=[x for x in xs if c-rho<=x<=c+rho]
    for a,b in zip(xs,xs[1:]):
        hi2=rho**2-(Fr(0) if a<=c<=b else min((a-c)**2,(b-c)**2)); y=Fr(0)
        for lo,up in sorted((r[2],r[3]) for r in R if r[0]<=a and b<=r[1]):
            if lo<=y and up>y: y=up
        if y*y<hi2: return False
    return True
def crossing(P,m):
    """Lemma 6 with every ingredient taken from the accepted statements; returns (decided, bounds of d mu/d eta on J)"""
    ea,eb,ja,jb=(1/q(m[k]) for k in ('Ra','Rb','Ja','Jb')); c=(ea+eb)/2; d=(ea-eb)/2; rho=q(m['rho']); g1,g2=q(m['g1']),q(m['g2'])
    pts={(q(r['Ra']),q(r['g']),r['n']) for r in P if r['kind']=='cover' and r['cls']=='II' and r['Ra']==r['Rb']}
    a=[(q(m[e]),q(m[E][i]),n) in pts for e,E in (('Ra','A'),('Rb','B')) for i,n in ((0,2),(1,0))]
    a+=[disc([tuple(q(r[k]) for k in ('e1','e2','h1','h2')) for r in P if r['kind']=='rectc' and r['cls']=='II' and q(r['g'])==g and r['n']==n],c,rho) for g,n in ((g1,2),(g2,0))]
    y=eb
    for lo,up in sorted((q(r['e1']),q(r['e2'])) for r in P if r['kind']=='nonreal' and r['cls']=='II' and q(r['g1'])<=g1 and q(r['g2'])>=g2):
        if lo<=y: y=max(y,up)
    a.append(y>=ea); x=d/rho; t=max(abs(ja-c),abs(jb-c))/rho; K=(g2-g1)/rho
    if not (x<1 and t<1): return False,a,None
    err=K*x*x/(1-x*x)+K*(1/(1-t)**2-1); lo=(q(m['A'][0])-q(m['B'][1]))/(2*d)-err; hi=(q(m['A'][1])-q(m['B'][0]))/(2*d)+err; return all(a) and lo*hi>0,a,(lo,hi)
def merged(P,c):
    L=sorted((q(r['Ra']),q(r['Rb']),r['n']) for r in P if r['kind']=='cover' and r['cls']==c and r['g']==0 and r['Ra']<r['Rb']); o=[]
    for a,b,n in L:
        if o and o[-1][2]==n and a<=o[-1][1]: o[-1][1]=max(o[-1][1],b)
        else: o.append([a,b,n])
    return o
def chain(L,a,b):
    """[a,b], a<b, lies in the union of the closed intervals L"""
    y=a
    for lo,up in sorted(L):
        if lo<=y: y=max(y,up)
    return y>=b
TABLE1=[l.split() for l in '''8.7 -0.00171 -0.00167;9 0.0004389 0.0004391;9.18 0.00153 0.00157;10 0.00528839 0.00528859;12 0.00806936 0.00807136
15 0.00440175 0.00442175;17 0.00078437 0.00098437;17.12 0.000638 0.000738;18 -0.000711 -0.000611'''.replace(';','\n').split('\n')]
SLOPE={'8.87':('0.0015','0.0121'),'17.5':('-0.0030','-0.0001')}      # Theorem 1.1(c)
def theorem(P,monos):
    ok=True; inside=lambda c,a,b,n: any(x<=q(a) and q(b)<=y and k==n for x,y,k in merged(P,c)); need=lambda s,v: (print("  %-78s %s"%(s,"proved" if v else "MISSING")),v)[1]
    print("accepted statements:",len(P))
    for c in ('I','III','IV','V'): ok&=need("class %s: no eigenvalue with real part >= 0 for Rm in [0.7, 17.7]"%c,inside(c,'0.7','17.7',0))
    for a,b,n in (('0.7','8.88',0),('8.99','17.5',2),('17.61','17.7',0)): ok&=need("class II: %d for Rm in [%s, %s]"%(n,a,b),inside('II',a,b,n))
    for m in monos:
        v,ing,b=crossing(P,m); s="" if b is None else "d mu/d eta in [%.4f, %.4f]"%(float(b[0]),float(b[1]))
        if v: b=sorted(-x/q(R)**2 for x in b for R in (m['Ja'],m['Jb'])); s+=", d mu/d Rm in [%.5f, %.5f]"%(float(b[0]),float(b[-1])); lo,up=SLOPE[str(m['Ja'])]; v=q(lo)<=b[0] and b[-1]<=q(up)
        ok&=need("one simple crossing in Rm in [%s, %s], %s"%(m['Ja'],m['Jb'],s),v)
    pt={(str(r['Ra']),r['n']) for r in P if r['kind']=='cover' and r['cls']=='II' and r['Ra']==r['Rb'] and r['g']==0}
    ok&=need("R1 in (8.933815795, 8.933817795)",{('8.933815795',0),('8.933817795',2)}<=pt); ok&=need("R2 in (17.554539263, 17.554739263)",{('17.554539263',2),('17.554739263',0)}<=pt)
    top=Fr(2,100)      # middle of the window: no real eigenvalue in [0, 0.02] and no eigenvalue with real part >= 0.02; near the ends this is part of the crossing lemma
    real=[(q(r['e1']),q(r['e2'])) for r in P if r['kind']=='nonreal' and r['cls']=='II' and q(r['g1'])<=0 and q(r['g2'])>=top]
    high=[(q(r['Ra']),q(r['Rb'])) for r in P if r['kind']=='cover' and r['cls']=='II' and r['n']==0 and 0<=q(r['g'])<=top]
    ok&=need("class II: no real eigenvalue >= 0 for Rm in [9.18, 17.12]",chain(real,1/q('17.12'),1/q('9.18')) and chain(high,q('9.18'),q('17.12')))
    one={(q(r['Ra']),q(r['g']),r['n']) for r in P if r['kind']=='cover' and r['cls']=='II' and r['Ra']==r['Rb']}
    for R,a,b in TABLE1: ok&=need("growth rate at Rm = %s in [%s, %s]"%(R,a,b),(q(R),q(a),2) in one and (q(R),q(b),0) in one)
    return ok
if __name__=="__main__":
    monos=[json.loads(l) for l in open(HERE+'/statements/ends.jsonl')]; monos=[m for m in monos if m['kind']=='mono']; assert len(monos)==2
    ok=theorem(load(sys.argv[1]),monos); print("RESULT program 1:","THEOREM COMPLETE" if ok else "INCOMPLETE"); sys.exit(not ok)
