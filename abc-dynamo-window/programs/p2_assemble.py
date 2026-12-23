"""Program 2, last step, written separately from p1_assemble.py: exact rational arithmetic, other algorithms (cells of the full grid of all cuts).
usage: p2_assemble.py LOGDIR"""
import sys, json, glob, os
from fractions import Fraction as Fr
F=lambda x: Fr(repr(x)); HERE=os.path.dirname(os.path.abspath(__file__))
def load(logdir,prog='p2_interval'):
    A=[]
    for f in glob.glob(os.path.join(logdir,prog+'_*of*.log')):
        for line in open(f):
            if line.startswith('{"accepted": true') and line.rstrip().endswith('}'): A.append(json.loads(line)['statement'])
    return A
def covered(iv,a,b):
    """[a,b] in the union of closed intervals"""
    x=a
    while x<b or x==a:
        y=max([v for u,v in iv if u<=x and v>=x],default=None)
        if y is None or (y<=x and x<b): return False
        if y>=b: return True
        x=y
    return True
def half_disc(rects,c,rho):
    """every cell of the grid of all cuts that meets the closed upper half disc lies in one of the rectangles"""
    X=sorted({x for r in rects for x in r[:2]}|{c-rho,c+rho}); Y=sorted({y for r in rects for y in r[2:]}|{Fr(0),rho})
    for a,b in zip(X,X[1:]):
        dx=max(a-c,c-b,Fr(0))
        for h,k in zip(Y,Y[1:]):
            if k<=0 or b<=c-rho or a>=c+rho or dx*dx+max(h,Fr(0))**2>rho*rho: continue
            if not any(r[0]<=a and b<=r[1] and r[2]<=h and k<=r[3] for r in rects): return False
    return bool(rects)
def crossing(acc,m):
    a,b=1/F(m['Ra']),1/F(m['Rb']); mid=(a+b)/2; d=(a-b)/2; rho=F(m['rho']); lo,hi=F(m['g1']),F(m['g2']); osc=hi-lo; t=d/rho; y=max(abs(1/F(m['Ja'])-mid),abs(1/F(m['Jb'])-mid))/rho
    pt=lambda R,g,n: any(s['kind']=='cover' and s['cls']=='II' and s['Ra']==s['Rb']==R and s['g']==g and s['n']==n for s in acc)
    ing=[pt(m['Ra'],m['A'][0],2),pt(m['Ra'],m['A'][1],0),pt(m['Rb'],m['B'][0],2),pt(m['Rb'],m['B'][1],0)]
    for g,n in ((m['g1'],2),(m['g2'],0)): ing.append(half_disc([tuple(F(s[k]) for k in ('e1','e2','h1','h2')) for s in acc if s['kind']=='rectc' and s['cls']=='II' and s['g']==g and s['n']==n],mid,rho))
    ing.append(covered([(F(s['e1']),F(s['e2'])) for s in acc if s['kind']=='nonreal' and s['cls']=='II' and s['g1']<=m['g1'] and s['g2']>=m['g2']],b,a))
    if t>=1 or y>=1: return False,ing,None
    e=sum(osc/rho*t**n for n in range(2,60,2))+osc/rho*t**60/(1-t*t)+osc/rho*(1/(1-y)**2-1)      # odd coefficients n >= 3; all n >= 2 of the derivative
    s=((F(m['A'][0])-F(m['B'][1]))/(2*d)-e,(F(m['A'][1])-F(m['B'][0]))/(2*d)+e); return all(ing) and (s[0]>0 or s[1]<0),ing,s
def slope_ok(m,s):
    """d mu/d Rm = -(d mu/d eta)/Rm^2 lies between the numbers printed in Theorem 1.1(c), on the whole interval [Ja,Jb]"""
    a,b=(.0015,.0121) if m['Ja']<10 else (-.0030,-.0001)
    return all(F(a)<=-x/F(R)**2<=F(b) for x in s for R in (m['Ja'],m['Jb']))
def theorem(acc,monos):
    ok=[]; C=lambda c,n: [(F(s['Ra']),F(s['Rb'])) for s in acc if s['kind']=='cover' and s['cls']==c and s['n']==n and s['g']==0]
    def line(text,v): ok.append(bool(v)); print(" ","[yes]" if v else "[NO] ",text)
    print("accepted statements",len(acc))
    for c in ('I','III','IV','V'): line("class %s, Rm in [0.7,17.7]: no growing or neutral mode"%c,covered(C(c,0),Fr('0.7'),Fr('17.7')))
    line("class II, Rm in [0.7,8.88]: none",covered(C('II',0),Fr('0.7'),Fr('8.88'))); line("class II, Rm in [8.99,17.5]: exactly two growing modes",covered(C('II',2),Fr('8.99'),Fr('17.5'))); line("class II, Rm in [17.61,17.7]: none",covered(C('II',0),Fr('17.61'),Fr('17.7')))
    for m in monos: v,ing,s=crossing(acc,m); line("monotone growth rate for Rm in [%s,%s], ingredients %s, d mu/d eta between %s"%(m['Ja'],m['Jb'],ing,s and "%.5f and %.5f"%tuple(map(float,s))),v and slope_ok(m,s))
    at=lambda R,g,n: any(s['kind']=='cover' and s['cls']=='II' and s['Ra']==s['Rb']==R and s['g']==g and s['n']==n for s in acc)
    line("first critical number between 8.933815795 and 8.933817795",at(8.933815795,0,0) and at(8.933817795,0,2)); line("second critical number between 17.554539263 and 17.554739263",at(17.554539263,0,2) and at(17.554739263,0,0))
    notreal=[(F(s['e1']),F(s['e2'])) for s in acc if s['kind']=='nonreal' and s['cls']=='II' and s['g1']<=0 and s['g2']>=.02]
    below=[(F(s['Ra']),F(s['Rb'])) for s in acc if s['kind']=='cover' and s['cls']=='II' and s['n']==0 and 0<=s['g']<=.02]
    line("class II, Rm in [9.18,17.12]: the growing modes are not real",covered(notreal,1/F(17.12),1/F(9.18)) and covered(below,F(9.18),F(17.12)))
    for R,a,b in ((8.7,-.00171,-.00167),(9.0,.0004389,.0004391),(9.18,.00153,.00157),(10.0,.00528839,.00528859),(12.0,.00806936,.00807136),(15.0,.00440175,.00442175),(17.0,.00078437,.00098437),(17.12,.000638,.000738),(18.0,-.000711,-.000611)): line("growth rate at Rm = %g in [%s,%s]"%(R,a,b),at(R,a,2) and at(R,b,0))
    return all(ok)
if __name__=="__main__":
    M=[m for m in map(json.loads,open(os.path.join(HERE,'statements','ends.jsonl'))) if m['kind']=='mono']; assert len(M)==2
    v=theorem(load(sys.argv[1]),M); print("RESULT program 2:","THEOREM COMPLETE" if v else "INCOMPLETE"); sys.exit(0 if v else 1)
