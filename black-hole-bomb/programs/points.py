#!/usr/bin/env python3
"""usage: points.py check | controls | make
check: for every line of data/points.json programs W and F prove that the disc |M w - centre| < 1e-33 contains exactly one mode (l=m).
controls: claims that must be refused, each for its own reason.   make: recomputes the centres (floating point, program F)."""
import sys, json, os, time
import wronskian as W, fraction as F
from flint import arb, acb, ctx
HERE=os.path.dirname(os.path.abspath(__file__)); F.setP(220); ctx.dps=70; RAD=33
LIST=(('0.6','0.15',1),('0.7','0.187',1),('0.8','0.24',1),('0.9','0.293',1),('0.95','0.3427',1),('0.99','0.42',1),('0.997','0.4505',1),('0.9975','0.4522',1),('0.99','0.84',2))
def dec(x,n=45):
    """integer x/2^P -> decimal string, n places"""
    q=abs(x)*10**n>>F.P; s=str(q).rjust(n+1,'0'); return ('-' if x<0 else '')+s[:-n]+'.'+s[-n:]
def terms(a,mu,re): f=float(mu); k=(f*f-float(re)**2)**.5; b=(1-float(a)**2)**.5; return k,b,int((100/(4*(4*k*b)**.5))**2)
def discF(a,mu,m,re,im,r=RAD):
    k,b,N=terms(a,mu,re); ok,q=F.certify(F.bof(a),F.fr(mu),F.cx(re,im),m,N,10,20,r); return bool(ok),q
def discW(a,mu,m,re,im,r=RAD):
    ctx.dps=70
    k,b,N=terms(a,mu,re); g=W.grid(k,b,40); ba=(1-arb(a)**2).sqrt(); ok,q,_,_=W.certify(ba,arb(mu),acb(arb(re),arb(im)),m,g,'1e-10','1e-20','1e-%d'%r); return bool(ok),q
def growth(disc,a,mu,m,re,im,r=RAD):
    """the claim 'there is a growing mode in the disc'"""
    ok,q=disc(a,mu,m,re,im,r)
    if not ok: return 'REFUSED: Rouche inequality fails, no zero proved in the disc (needed radius %.1e)'%q
    if not float(im)>10.**-r: return 'REFUSED: one mode in the disc, but Im w = %.6e is negative: decay'%float(im)
    return 'PROVED'
def find(a,mu,m,start=None):
    f=float(mu); w0=start or f*(1-f*f/(2*(m+1)**2)-f**4*(.13 if m==1 else .03)); k,b,N=terms(a,mu,w0); bb=F.bof(a)
    z=F.root(bb,F.fr(mu),F.cx('%.15f'%w0,'0'),m,1500,tol=F.ONE//10**12); return F.root(bb,F.fr(mu),z,m,N,w1=(z[0]+F.ONE//10**13,z[1],0),tol=F.ONE//10**44)
if __name__=='__main__':
    c=sys.argv[1]
    if c=='make': json.dump([dict(a=a,mu=mu,m=m,re=dec(z[0]),im=dec(z[1])) for a,mu,m in LIST for z in [find(a,mu,m)]],open(HERE+'/data/points.json','w'),indent=0)
    P=json.load(open(HERE+'/data/points.json')); bad=0
    if c in ('check','make'):
        for p in P:
            v=[growth(d,p['a'],p['mu'],p['m'],p['re'],p['im']) for d in (discW,discF)]; bad+=v!=['PROVED']*2
            print('a=%s mu=%s l=m=%d Re=%s Im=%s W:%s F:%s'%(p['a'],p['mu'],p['m'],p['re'],p['im'],*v),flush=True)
        print('RESULT points: %d growing modes, radius 1e-%d, both programs %s'%(len(P),RAD,'FAIL' if bad else 'OK'))
    if c=='controls':
        p=[q for q in P if q['a']=='0.99' and q['mu']=='0.42'][0]; n=0
        z=find('0','0.42',1,.4075); y=find('0.99','0.449',1); im=p['im'][:22]+str((int(p['im'][22])+1)%10)+p['im'][23:]
        for name,arg,why in (('no spin, a=0, mu=0.42',('0','0.42',1,dec(z[0]),dec(z[1])),'negative'),('digit 21 of the rate altered, a=0.99, mu=0.42',('0.99','0.42',1,p['re'],im),'Rouche'),
                             ('mass above the critical mass, a=0.99, mu=0.449',('0.99','0.449',1,dec(y[0]),dec(y[1])),'negative')):
            for nm,d in (('W',discW),('F',discF)):
                v=growth(d,*arg); hit=v.startswith('REFUSED') and why in v; n+=hit; print('control %s, program %s: %s'%(name,nm,v),flush=True)
        import region_f1 as R1, region_f2 as R2
        c1=json.loads(open(HERE+'/data/region_f1.jsonl').readline())['cells'][20]; v=R1.recheck(c1); d=dict(c1); d['n']=c1['n']+.15; u=R1.recheck(d); n+=(v is True)+(u is not True); print('control region F1: stored cell %s; same cell with the reference moved by 0.15: REFUSED: %s'%(v,u))
        c2=json.loads(open(HERE+'/data/region_f2.jsonl').readline())['cells'][20]; g=lambda n0:R2.cell(c2['b'],c2['H'][0],c2['s'],c2['H'][1],n0,tuple(c2['g']),1); v,u=g(c2['n']),g(c2['n']+.15); n+=(v is not None)+(u is None); print('control region F2: stored cell %s; same cell with the reference moved by 0.15: %s'%(v is not None,'REFUSED: no disc with one zero' if u is None else 'accepted'))
        print('RESULT controls: %d of 10 as expected %s'%(n,'OK' if n==10 else 'FAIL'))
