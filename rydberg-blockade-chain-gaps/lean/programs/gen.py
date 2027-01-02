# exact certificates for the box rows: every number rounded to a safe side, every inequality tested in exact fractions
from fractions import Fraction as F
from math import isqrt, log10, floor
import sys
def rnd(x,up,k=5):
    x=F(x)
    if x<=0: return F(0) if (x==0 or up) else -rnd(-x,True,k)
    e=floor(log10(float(x)))-k+1; q=F(10)**e; n=x/q; n=n.__floor__()+(1 if up and n.denominator!=1 else 0); return n*q
up=lambda x,k=5: rnd(x,True,k); dn=lambda x,k=5: rnd(x,False,k)
def iroot(n,p):          # integer part of n^(1/p)
    lo,hi=0,1<<(n.bit_length()//p+1)
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**p<=n: lo=mid
        else: hi=mid-1
    return lo
def root(x,p,upw):       # rational below or above x^(1/p), absolute error 10^-20
    k=10**20; return F(iroot((x*k**p).__floor__(),p)+(1 if upw else 0),k)
def near1(y,k=5): return 1-up(1-y,k) if y<1 else F(1)   # a number a bit below y<1 with short 1-y
def point(u,d,e,v):
    ex=(1-v)*(1+(1-d)**2)**2; Sq=dn(ex/2,7)
    b=(1+e)*(2+u)<=2*(1-v)*(1-d)*(1+(1-d)**2)
    G=up(((1+e)*((2-d+u) if b else (2+u))**2-ex)/2); s=up(G/(1-2*G))
    assert d<=1 and G<F(1,4) and (1+e)*(2+u)**2<6-4*G and G<=s*(1-2*G) and s*s<=Sq,('point',float(G))
    return dict(G=G,Sq=Sq,s=s,b=b)
def out(v,t,e,tol=F(1,200)):
    assert t<F(11,20) and 0<=v<=F(1,25) and e>=0,('out',float(v),float(t))
    r=F(2,5); S=[]
    while len(S)<12:
        a=up((v*(1-r)**2+e*t*t)/((1-r)*(1-r-t)),4); b=up(((v+3*r*r)*(1-r)**2+e*t*t+2*t*r*r)/(2*(1-r)**2),4)
        c=min(a,b)
        if c>=r*(1-tol): break
        S.append(('one' if a<=b else 'two',r,c)); r=c
    return r,S
def onum(v,t,e):
    R,S=out(v,t,e); rho=up(2*R*R/(1-v)); assert rho<1; return dict(v=v,t=t,e=e,R=R,rho=rho,S=S)
def row(u,d,e1,e2,v,Gam,c):
    P1=point(u,d,e1,v); s=P1['s']; sig=dn(P1['Sq']-s*s,6)
    A=near1(root((1-d)**5,2,False)); B=near1(root((sig/2)**5,4,False)); C=near1(root((sig-1)**5,4,False))
    o=1-A+u*u; x=near1((B-s*s-o*o)/B)
    d2=up(1-root(x,2,False)); u2=up(root(2*s*s/sig,2,True))
    assert A*A<=(1-d)**5 and B**4<=(sig/2)**5 and C**4<=(sig-1)**5 and 1<=sig<=2 and o*o<B+C-s*s and x*B<=B-s*s-o*o and (1-d2)**2<=x and 2*s*s<=u2*u2*sig
    t=up((2+s*s)/(1+(1-d)**2)**2); q=(1+(1-d2)**2)**2; q4=(1+(1-d2)**4)**2; D4=(1+(1-d)**4)**2
    ee=lambda a,b: max(F(0),up(2*a/b-1))
    P2=point(u2,d2,e2,v); ea=ee(2+P2['s']**2,q); Oa=onum(v,t,ea); v2=up(1-(1-Oa['rho'])**2)
    if v2>v: v2=v
    P3=point(u2,d2,e2,v2); s3=P3['s']; e1n=ee(2+s3**2,q); Ob=onum(v,t,e1n); rb=Ob['rho']
    e2n=up((4*(e1n+1-(1-rb)**2)*(1-rb)**2+8*rb**4)/(1-rb)**4)
    v4=up(1-sig**2/(2+u**4)**2); t4=up((2+s**4)/D4); Oc=onum(v4,t4,ee(2+s3**4,q4)); vn=up(1-(1-Oc['rho'])**2)
    un=up(u2*u2); dn_=up(1-(1-d2)**2)
    v5=up(1-sig**2/(2+u**2)**2); t5=up((2+s**2)/D4); Od=onum(v5,t5,ee(2+s3**2,q4)); r=Od['rho']
    g=up(root(Od['e']+1-(1-r)**2,2,True)); de=up(g/(1-r-g))
    assert Od['e']+1-(1-r)**2<=g*g and g<1-r
    assert 2*Od['R']*Gam*(1-r+g)<=(1-r-g)*(1-v5),'gap'; assert de*Gam<=c,('split',float(de*Gam),float(c))
    return (un,dn_,e1n,e2n,vn),dict(P1=P1,sig=sig,A=A,B=B,C=C,x=x,u2=u2,d2=d2,P2=P2,t=t,Oa=Oa,v2=v2,P3=P3,Ob=Ob,Oc=Oc,Od=Od,g=g,de=de)
L=lambda x: '%d'%x if x.denominator==1 else '%d / %d'%(x.numerator,x.denominator)
def lp(p,ind): 
    w='Or.inr ⟨by norm_num, by norm_num⟩' if p['b'] else 'Or.inl (by norm_num)'
    return '⟨by norm_num, by norm_num, by norm_num, by norm_num, %s, by norm_num, by norm_num, by norm_num⟩'%w
def lo(o):
    e='.start'
    for k,r,c in o['S']: e='(.%s (%s) _ %s (by norm_num) (by norm_num))'%(k,L(r),e)
    return '⟨by norm_num, by norm_num, by norm_num, by norm_num,\n      %s, by norm_num, by norm_num⟩'%e
def lean(name,D,N,i,Gam,c):
    f=[('G',i['P1']['G']),('Sq',i['P1']['Sq']),('s',i['P1']['s']),('σ',i['sig']),('A',i['A']),('B',i['B']),('C',i['C']),('x',i['x']),('u₂',i['u2']),('d₂',i['d2']),
     ('G₂',i['P2']['G']),('Sq₂',i['P2']['Sq']),('s₂',i['P2']['s']),('t',i['t']),('ea',i['Oa']['e']),('Ra',i['Oa']['R']),('ρa',i['Oa']['rho']),('v₂',i['v2']),
     ('G₃',i['P3']['G']),('Sq₃',i['P3']['Sq']),('s₃',i['P3']['s']),('Rb',i['Ob']['R']),('ρb',i['Ob']['rho']),('v₄',i['Oc']['v']),('t₄',i['Oc']['t']),('e₄',i['Oc']['e']),('Rc',i['Oc']['R']),('ρc',i['Oc']['rho']),
     ('v₅',i['Od']['v']),('t₅',i['Od']['t']),('e₅',i['Od']['e']),('R',i['Od']['R']),('ρ',i['Od']['rho']),('g',i['g']),('δ',i['de'])]
    s='noncomputable def %s : Row %s where\n'%(name,' '.join('(%s)'%L(z) for z in (*D,*N,Gam,c)))
    for a in range(0,len(f),5): s+='  '+'; '.join('%s := %s'%(n,L(z)) for n,z in f[a:a+5])+'\n'
    sp=dict(P1=lp(i['P1'],0),O='⟨'+', '.join(['by norm_num']*21)+'⟩',P2=lp(i['P2'],0),Oa=lo(i['Oa']),P3=lp(i['P3'],0),Ob=lo(i['Ob']),Oc=lo(i['Oc']),Od=lo(i['Od']))
    for n in 'P1 hσ O P2 hs₂ ht ha Oa hv₂ P3 hs₃ h1 Ob h2 hv₄ ht₄ he₄ Oc hv\' hu\' hd\' hv₅ ht₅ he₅ Od g0 hg g1 hδ hγ δ0 hc'.split(): s+='  %s := %s\n'%(n,sp.get(n,'by norm_num'))
    return s
def box(pre,m,k,title):
    D=(F(m),)*5; c=F(1,8); Gam=up(F(40,39)**k,6); defs=[]; rows=[]; j=0
    while True:
        ok=max(D)<=F(1,10000) and Gam*1700*max(D)<=1
        if ok: break
        N,i=row(*D,Gam,c); defs.append(lean('%s%d'%(pre,j),D,N,i,Gam,c)); rows.append((D,Gam,c))
        G2=up(Gam**2,6); print(pre,j,' '.join('%.3g'%float(z) for z in N),'G %.4g'%float(G2),'s %.3g'%float(i['P1']['s']),'dG/c %.3f'%float(i['de']*Gam/c)); D=N; Gam=G2; c*=2; j+=1
    m9=up(max(D),2)
    rows.append((D,Gam,c)); print(pre,'closes at',j,float(Gam*1700*m9)); assert Gam*1700*m9<=1
    return defs,rows,m9
if __name__=='__main__':
    dst=sys.argv[1]
    h=lambda imp,doc: '\n'.join('import '+z for z in imp)+'\n\n/-! %s -/\n\nnamespace TwoLevel\n\n'%doc
    for pre,m,k,fn in (('a',F(21,5000),1,'BoxA'),('b',F(3,1000),16,'BoxB')):
        defs,rows,m9=box(pre,m,k,fn); parts=[defs[i:i+3] for i in range(0,len(defs),3)]; names=[]
        for n,p in enumerate(parts):
            names.append('%s%d'%(fn,n+1))
            open(dst+'/%s%d.lean'%(fn,n+1),'w').write(h(['TwoLevel.Row','Mathlib.Tactic.NormNum'],'Lemma 6, rows of the box %s: exact numbers, written by programs/gen.py.'%L(m))+'\n'.join(p)+'\nend TwoLevel\n')
        J=len(defs); s=h(['TwoLevel.Close']+['TwoLevel.'+z for z in names],'Lemma 6 for the box %s: the rows one after the other, then Lemma 5.'%L(m))
        al=lambda r: ' '.join('(%s)'%L(z) for z in (*r[0],r[1],r[2]))
        s+='theorem good_%s%d : Good %s :=\n  (good_close (m := %s) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono\n    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n\n'%(pre,J,al(rows[J]),L(m9))
        for j in range(J-1,-1,-1): s+='theorem good_%s%d : Good %s :=\n  %s%d.good (Γ\' := %s) (by norm_num)\n    (by rw [show (2 : ℝ) * (%s) = %s by norm_num]; exact good_%s%d)\n\n'%(pre,j,al(rows[j]),pre,j,L(rows[j+1][1]),L(rows[j][2]),L(rows[j+1][2]),pre,j+1)
        open(dst+'/%s.lean'%fn,'w').write(s+'end TwoLevel\n')
