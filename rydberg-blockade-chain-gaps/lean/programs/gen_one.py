# exact rows for the rule with one level: box p, q <= 1/10; same rounding rules as gen.py
import sys, importlib.util
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location('gen',sys.argv[2]); g=importlib.util.module_from_spec(sp); sp.loader.exec_module(g)
up,dn,root,L=g.up,g.dn,g.root,g.L
def half(y):                       # r with 2r(1-r) >= y, as small as five digits allow
    r=up((1-root(1-2*y,2,False))/2); assert y<=2*r*(1-r) and r<F(1,2); return r
def sq(r): return up(1-(1-r)**4/((1-r)**2+r*r)**2)
def row(p,q,Gam):
    r1=half(1-(1-q)*(1-p)**2); pn=sq(r1); r2=half(1-(1-pn)*(1-q)**2); qn=sq(r2)
    ra=half(p); ka=up(ra/(1-ra)); rb=half(pn); kb=up(rb/(1-rb)); h=dn((1-q)/(1+kb)); tau=dn(h*h*(1-kb)/(1+ka*ka)**2); r=half(1-tau)
    assert r*Gam<=1-r,(float(r),float(Gam)); return pn,qn,(r1,r2,ra,ka,rb,kb,h,tau,r)
p=q=F(1,10); Gam=up(F(40,39)**24,6); j=0; out=[]; rows=[]
while not (max(p,q)<=F(1,1000) and Gam*5*max(p,q)<=1):
    pn,qn,z=row(p,q,Gam); rows.append((p,q,Gam)); print(j,float(pn),float(qn),'G',float(Gam),'r G/(1-r)',float(z[-1]*Gam/(1-z[-1])))
    s='noncomputable def o%d : OneRow %s where\n  '%(j,' '.join('(%s)'%L(t) for t in (p,q,pn,qn,Gam)))
    s+='; '.join('%s := %s'%(n,L(t)) for n,t in zip(('r₁','r₂','ra','ka','rb','kb','h','τ','r'),z))+'\n'
    for n in "p0 q0 p0' hr₁ r₁2 hp' hr₂ r₂2 hq' hra ra2 hka hrb rb2 hkb kb1 h0 hh hτ hr r2 hΓ".split(): s+='  %s := by norm_num\n'%n
    out.append(s); p,q,Gam=pn,qn,up(Gam**2,6); j+=1
rows.append((p,q,Gam)); m=up(max(p,q),2); print('closes at',j,float(Gam*5*m)); assert Gam*5*m<=1
al=lambda r:' '.join('(%s)'%L(t) for t in r)
s='\n'.join(out)+'\ntheorem one_good_%d : OneGood %s :=\n  (one_good_close (m := %s) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)\n'%(j,al(rows[j]),L(m))
for i in range(j-1,-1,-1): s+='\ntheorem one_good_%d : OneGood %s :=\n  o%d.good (by norm_num) one_good_%d\n'%(i,al(rows[i]),i,i+1)
t=open(sys.argv[1]).read(); a=t.index('ROWS') if 'ROWS' in t else t.index('noncomputable def o0'); b=t.index('end TwoLevel'); open(sys.argv[1],'w').write(t[:a]+s+'\n'+t[b:])
