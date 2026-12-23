# Program B for Proposition 5.3 (case d3-half); the same inequality as program A, own boxes and own code.  Ball arithmetic (python-flint / Arb, 100 bits) for all constants, the table of nodes and the final
# inequality; the sums over adaptively refined cells are done by cert_b_all.cpp in outward-rounded interval arithmetic.
# Boxes and multipliers: boxes_b_all.json, from a floating-point search that is no part of the proof.  usage: cert_b_all.py [case ...]
import json,subprocess,sys,math,os,tempfile,time
from fractions import Fraction as Fr
from flint import arb,fmpq,ctx
ctx.prec=100
q=lambda x:arb(fmpq(Fr(x).numerator,Fr(x).denominator))          # exact value of a double / fraction
def iv(x):                                                            # outward double interval of a ball
    m=float(x.mid()); r=float(x.rad())*1.01+abs(m)*4e-16+1e-300; return '%r %r'%(m-r,m+r)
def umax(L):                                                          # upper bound of the maximum
    M=L[0]
    for x in L[1:]: M=M.max(x)
    return M
def powr(x,a,b): return arb(0) if x==0 else x**(arb(a)/b)
NL=11
def lower(exe,S,d,th,box,par,tol):
    f1,f2,cs,y1,y2=box; reg,e,l,vt=par; U=reg=='U'; f1,f2,y1,y2,e,l,vt,S=[q(z) for z in (f1,f2,y1,y2,e,l,vt,S)]
    if cs==1: y1=y2=arb(0)
    half=bool(S==q(.5)); assert half or S>=1
    assert vt>0 and vt<=1 and l*d<2 and y1>=0 and y2<=1 and f2<=1
    phi2=arb(1) if U else powr(f2,2,d)
    if U: assert f1>0 and e<=1
    else: assert e*phi2<=1 and d*e*phi2<2 and l*phi2*d<2
    K=16; als=[];bes=[]
    gl=lambda f:f*(2-f)+(-th*powr(f,5,3)/(2*d) if cs==1 else y1*f*f)
    for k in range(K):
        a=f1+(f2-f1)*k/K; b=f1+(f2-f1)*(k+1)/K; gb=b*(2-b)+(0 if cs==1 else y2*b*b)
        pw=arb(1) if (U or d==2) else powr(b,1,3); gof=gb if U else 2-(1-y2)*a; fo=b if U else arb(1)
        T4=gof*gb if half else 4*fo*b
        als.append(pw*(2*gof+2*(1-a)*fo*(vt+y2/vt)+T4)+2*(1-a)*th/(2*d*vt)*(powr(b,2,3) if U else 1))
        g=gl(a); g=g.max(arb(0)); bes.append(4*(1-a)**2-g*g if half else 4-8*a)
    # beta: g is increasing (T=0) but only g(a)>=... is used; for case 1 g(f)=f(2-f)-th f^(5/3)/(2d) is increasing for th<=.3 (derivative 2-2f-..<0 near f=1): take min of the ends
    if cs==1: bes=[4*(1-(f1+(f2-f1)*k/K))**2-(gl(f1+(f2-f1)*k/K).min(gl(f1+(f2-f1)*(k+1)/K)).max(arb(0)))**2 for k in range(K)]
    al=2*d*S*S*umax(als); be=2*d*S*S*umax(bes+[arb(0)])
    zb=2*S*(1-f2); T=th*S*S*(powr(f2,5,3) if U else f2)/(2*S+1).log()
    n=1<<NL; thm=arb.pi() if U else q(float((1-d*e*phi2).acos().upper())*(1+1e-12))
    if not U: assert 1-thm.cos()>=d*e*phi2 and thm<arb.pi()
    rows=['%d %d %r %d'%(d,1 if bool(th==0) else 0,tol,NL)]+[iv(z) for z in (e,l,al,be,zb,T,1/phi2,1/arb.pi(),thm/n)]
    # measure: ds/pi = dtheta/(pi*phi): absorbed as volfac=1/(pi*phi)
    rows[8]=iv(1/(arb.pi()*phi2.sqrt()))
    rows+=['0 0']+[iv((thm*k/(2*n)).sin()**2) for k in range(1,n)]+(['1 1'] if U else [iv((thm/2).sin()**2)])
    # upper values of omega_j/phi^2 over the box, needed in the upper bound of M: value at f1 (it increases when f decreases); s_k=theta_k/phi
    ph1=arb(1) if U else powr(f1,1,d); sk=[thm*k/n/phi2.sqrt() for k in range(n+1)]
    rows+=[iv(2*(ph1*s/2).sin()**2/ph1**2) if ph1>0 else iv(s*s/2) for s in sk]
    o=subprocess.run([exe],input='\n'.join(rows)+'\n',capture_output=True,text=True).stdout.split(); I=float(o[0])
    if not math.isfinite(I) or o[2]!='0': return arb(-9),int(o[1])
    I=q(I)/(S*S)
    if U: F=(gl(f1)*(1-l*d/2)-(1-e)*2*f1).min(gl(f2)*(1-l*d/2)-(1-e)*2*f2)-I; s=F/(e*f2*(2-f2))
    else: F=2*e-(arb(1) if d==2 else powr(f2,1,3))*(1-y1)-(th/(2*d) if cs==1 else 0)-l*arb(d)/2*(2-(1-y1)*f1)-I; s=F/(2*e)
    return s,int(o[1])
def cover(bx,case):                                                   # exact: the boxes cover [0,1]x[0,1] (case 0: y>=0; case 1: y<0, f only)
    R=[tuple(map(Fr,(b[0],b[1],b[3],b[4]))) for b in bx if b[2]==case]
    if not R: return False
    if case==1: R=[(a,b,Fr(0),Fr(1)) for a,b,_,_ in R]
    xs=sorted({x for r in R for x in r[:2]}); ys=sorted({y for r in R for y in r[2:]})
    return (xs[0],xs[-1],ys[0],ys[-1])==(0,1,0,1) and all(any(r[0]<=a and b<=r[1] and r[2]<=c and e<=r[3] for r in R) for a,b in zip(xs,xs[1:]) for c,e in zip(ys,ys[1:]))
if __name__=='__main__':
    t0=time.time(); here=os.path.dirname(os.path.abspath(__file__)); D=json.load(open(os.path.join(here,'boxes_b_all.json'))); P=sys.argv[1:] or list(D); res=[]
    with tempfile.TemporaryDirectory() as tmp:
        exe=os.path.join(tmp,'cells'); subprocess.run([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-o',exe,os.path.join(here,'cert_b_all.cpp')],check=True)
        for k in P:
            J=D[k]; bx=[z[0] for z in J['boxes']]; cov=lambda b:cover(b,0) and (J['th']==0 or cover(b,1)); ok=cov(bx); red=cov(bx[1:]); bad=0; W=9.; tg=q(Fr(str(J['target']))); up=q(Fr(1,2)); hit=0
            for b,p in J['boxes']:
                for tol in (1e-6,1e-7,2e-8):
                    s,_=lower(exe,J['S'],J['d'],q(Fr(str(J['th']))),b,p,tol)
                    if s>tg: break
                W=min(W,float(s.lower())); bad+=0 if s>tg else 1; hit+=1 if s>up else 0
            print('%s: d=%d S%s%s theta=%s: n_0 >= %s (S^2-m^2) %s, %d boxes, area covered %s (with one box removed: %s), smallest certified ratio %.4f; control: the constant 1/2 is refused in %d boxes'%(k,J['d'],'=' if J['S']==.5 else '>=',Fr(J['S']),Fr(str(J['th'])),J['target'],'PROVED' if ok and not bad else 'NOT PROVED',len(bx),ok,red,math.floor(W*1e4)/1e4,len(bx)-hit),flush=True)
            res.append(ok and not bad and not red and hit<len(bx))
    print('RESULT cert_b_all %s %s'%(' '.join(P),'OK' if all(res) else 'FAIL')); print('time %.0f s'%(time.time()-t0),file=sys.stderr); sys.exit(0 if all(res) else 1)
