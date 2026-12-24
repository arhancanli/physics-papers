"""Check program: last step in interval arithmetic (mpmath.iv), arranged differently: everything uses only |L~^-1 g| <= |g|/t', so no value 'on the block' is needed.
Inputs: the bounds proved by programs 1 and 2, rounded outward (compared with their output files, if these are in the folder OUT), kappa, c, theta, s0. The radius is larger than in the theorem.
Statement tested: exists rho with the contraction on |w|<=rho for |s|<=s0; eta>0; eta s0 > eta1."""
from mpmath import iv,mp
import sys
iv.prec=100;I=iv.mpf;up=lambda x:I(x.b);dn=lambda x:I(x.a);sq=iv.sqrt;pi=iv.pi
def beta():      # |b(v,w,e)| <= beta|v||w||e| : Hoelder, ||f||_4^2<=||f||_2^{1/2}||f||_6^{3/2}, Poincare 2/pi, Sobolev in R^3 with trapezoid cut-offs (ramps h1,h2) averaged over translations
    lx,lz=2*pi/(I(114)/100),2*pi/(I(5)/2);S3=4/(3*iv.exp(iv.log(2*pi*pi)*2/3));best=None
    for h1,h2 in ((I(1),I(21)/20),(I(3)/2,I(5)/4)):
        A,B=lx+2*h1/3,lz+2*h2/3;f6=S3*(A*B+(2*B/h1+2*A/h2)*4/pi**2)/iv.exp(iv.log(lx*lz)/3);b=sq(2/pi)*iv.exp(iv.log(f6)*3/4);best=b if best is None or b.b<best.b else best
    return up(best)
def run(o,kap,c,th,s0,tell=True):
    R=I('218.029747492807');be=beta();N=up(R*be);G=up(4/pi*R*I(o['supq']));k=I(str(kap));c=I(str(c))*(1+I('1e-6'));th=I(str(th));q=I('1.000001');ps=q
    dL=up(4/pi*R*I(o['w'])+I(o['a'])*q+th*(I(o['du'])*q+I(o['ul'])*I(o['dq'])));t=dn((sq(1+4*c*k)-1)/(2*c)-dL);a,F0,b,qq,m=[I(o[x]) for x in ('a','F0','b','qq','m')];g=I(o['gam']);psu=I(o['su']);psq=I(o['sq']);pa=I(o['pa']);pF=I(o['pF']);P=dn(th*psu-pa)
    if not t.a>0: return None
    e=lambda s,r:up(s*(th*q*q+G)+2*r*(th*q+N));s=I(str(s0));z=I(0)
    def ball(s):
        y=up((F0+s*a+s*s*qq)/t);r=y
        for _ in range(500):
            r2=up((y+e(s,r)*r/t)*(1+I('1e-9')))
            if r2.b<=r.a and e(s,r).b<t.a: return r
            r=up(r2*(1+I('1e-6')))
            if r.b>1e-2: return None
    r,r0=ball(s),ball(z)
    if r is None or r0 is None: return None
    W=lambda s,r:up((a+th*q*q*r+2*s*qq+G*r)/dn(t-e(s,r)));W1,W0=W(s,r),W(z,r0);W2=up(2*(th*q*W1*(q+W1)+qq+G*W1+N*W1*W1)/dn(t-e(s,r)));ep=lambda s,r:up(th*q*(s*psq+ps*r)+th*q*r*ps+s*m+2*N*ps*r)
    eta=dn(2*g-(b+ep(s,r))*W2-2*th*q*W1*(psq+ps*W1)-2*(m*W1+N*ps*W1*W1));e1=up(pa+(th*q*psq+m)*r0+(ep(z,r0)+b)*W0)
    if not eta.a>0: return None
    st=up(e1/eta);ratio=(st/s).b;tau=up(th/P*(pF+st*pa+b*r+st**2*g*I('1.0001')+th*q*r*(st*psq+ps*r)+st*m*r+N*ps*r*r));dR=up(R*tau/(1-tau));f=lambda x:mp.nstr(mp.mpf(x.b),6)
    if tell: print('  t\' >= %s |L~-L_c| <= %s beta %s ; rho %s rho0 %s W1 %s W2 %s ; eta %s (2 gamma %s) eta1 %s ; |s*| <= %s ratio %.4f ; |R*-R0| <= %s ; |tau| in N <= %s'%(f(t),f(dL),f(be),f(r),f(r0),f(W1),f(W2),mp.nstr(mp.mpf(eta.a),6),f(2*g),f(e1),f(st),float(ratio),f(dR),f(th*q*r)))
    return float(ratio)
# every absolute value rounded up, gamma and <psi,u0> rounded down
bounds=dict(F0='1.07e-9',a='1.21e-8',b='1.23e-9',qq='1.6656',m='1.8539',gam='0.0754536',su='0.130693',sq='0.046316',pa='2.7e-10',pF='1.1e-10',supq='0.3812',w='5.86e-6',du='6e-5',dq='2e-4',ul='1.317')
def covered(o):      # are the outputs of programs 1 and 2 inside the bounds used here?
    import os,json;D=os.environ.get('OUT','.')+'/';A=dict(F0='F0',a='Lq',b='Lpsi',qq='bqq',m='mpsi',gam='gamma',su='psiu',sq='psiq',pa='psiLq',pF='psiF',supq='supq',w='w',du='dU',dq='dQ',ul='ul');B=dict(F0='res',a='a',b='b',qq='second',m='cross',gam='second_at',su='sF',sq='sq',pa='a_at',pF='res_at',supq='supq',w='w',du='hh',dq='kk',ul='LL')
    for name,f,M in (('program 1',D+'rest1_data.json',A),('program 2',D+'rest2_data2.json',B)):
        if not os.path.exists(f): print('  '+name+': output not found, not compared');continue
        d=json.load(open(f));ok=True
        for k,v in M.items():
            x=d[v];x=x if isinstance(x,list) else [x,x];y=min(x) if k in ('gam','su') else max(map(abs,x))**(.5 if k in ('du','dq','ul') else 1.);ok&=(y>=float(o[k]) if k in ('gam','su') else y<=float(o[k]))
        assert ok,name;print('  '+name+': all its bounds are covered by the numbers used here')
if __name__=='__main__':
    o=dict(bounds)
    for a in sys.argv[1:]: k,v=a.split('=');o[k]=v
    covered(o);print('at the constants of the paper (kappa .05, c 60, theta 2, s0 2.25e-5), without the value on the block:');r=run(o,.05,60,2,2.25e-5);print('RESULT final',"OK: quadratic fold, ratio %.4f"%r if r is not None and r<1 else 'FAIL')
    print('smallest kappa that still closes (best s0 on a grid), by residual:')
    for F in ('1.07e-9','1e-8','2.3e-8','5e-8'):
        o2=dict(o,F0=F);res=[]
        for kap in (.02,.025,.03,.035,.04,.045,.05,.06,.08):
            x=[t for t in (run(o2,kap,60,2,s0,False) for s0 in (4e-6,6e-6,9e-6,1.3e-5,1.8e-5,2.25e-5,3e-5,4e-5,6e-5)) if t is not None];res.append('%.3f:%s'%(kap,'%.3f'%min(x) if x else '-'))
        print('  |F0| <=',F,' ratio eta1/(eta s0):',' '.join(res))
