# raw balls of engine_R against the matrices of program A
import sys, json, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import mid_A as A; from flint import arb, arb_poly, ctx; from fractions import Fraction as Fr
fd, md, n, nb, qs = sys.argv[1:6]; d=json.load(open('%s/fam%s.json'%(fd,n))); ion=json.load(open('%s/ion%s.json'%(fd,n))); ls=lambda s:[os.path.join(md,f) for f in os.listdir(md) if f.startswith(s)]; M=A.matrix(ls('fam%s_'%n)); F=A.Fam(d,M,ion,A.matrix(ls('ion%s_'%n))); nf=len(d['C']); Q=json.load(open(qs))[n]
fr=lambda v:arb(Fr(v).numerator)/Fr(v).denominator; ok=True
for l in open(nb):
    v=json.loads(l); R=fr(v['R']); ta=R-arb(repr(d['Rc'])); k=R/2; q=sum(fr(c)*ta**i for i,c in enumerate(Q['q'])); s=sum(fr(c)*ta**i for i,c in enumerate(Q['s'])); e=lambda p:p(ta); t=[ta**i for i in range(nf)]; u=[-R*i*ta**(i-1) if i else arb(0) for i in range(nf)]; P=lambda L:{a:[arb_poly([x]) for x in w] for a,w in L.items()}
    r=P({'K':t,'V':[k*x for x in t],'P':[-k*k*q*x for x in t]}); z=P({'K':[a+b for a,b in zip(u,t)],'V':[k*a for a in u],'P':[-k*k*(q*a+s*b) for a,b in zip(u,t)]}); c={'N':e(F.N),'tT':e(F.T),'tH':e(F.T)+k*e(F.V),'uH':e(F.Tu)+k*e(F.Vu),'pu':e(F.pu),'uu':e(F.un),'rr':A.form(M,r,r,'r',nf)(arb(0)),'zz':A.form(M,z,z,'r',nf)(arb(0))}
    f=(c['N']/fr(v['N'][0])).mid(); f=arb(round(float(f)*2))/2; o=[]
    for key in c: b=fr(v[key][0])+arb(0,v[key][1]); ov=(c[key]/f).overlaps(b); ok&=ov; o.append('%s %s %.0e'%(key,'overlap' if ov else 'DISJOINT',float(abs(c[key]/f-b).upper()/abs(b).lower())))
    print('R',v['R'],'factor',f,' '.join(o))
print('RESULT enclosures of A and B overlap:', 'OK' if ok else 'FAIL')
