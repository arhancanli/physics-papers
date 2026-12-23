# Program A.  Proves Proposition "Certificate": in every box (rho,y) the right side of the final inequality, divided by (1-c0) rho, is at least SMIN.
# Constants and node tables: ball arithmetic (Arb).  Sums over cells in p: cert_a.cpp, doubles widened outward.  A box that is refused is halved, with the same multipliers.
# usage: cert_a.py [boxes] [energy] [cover]          default: all three;   --part i/n treats every n-th box
#        --smin X, --switch U*, --file F, --drop i, --depth k are for the controls
import sys,os,subprocess,tempfile,shutil,argparse
from fractions import Fraction as Fr
from flint import arb,ctx
ctx.prec=120
HERE=os.path.dirname(os.path.abspath(__file__))
ap=argparse.ArgumentParser(); ap.add_argument('parts',nargs='*',default=[]); ap.add_argument('--smin',default='21/2000'); ap.add_argument('--switch',default='43/2')
ap.add_argument('--file',default=os.path.join(HERE,'boxes_a.txt')); ap.add_argument('--depth',type=int,default=7); ap.add_argument('--drop',type=int,default=-1); ap.add_argument('--part',default='1/1')
A=ap.parse_args(); PI,PN=[int(x) for x in A.part.split('/')]; parts=A.parts or ['energy','cover','boxes']
q2=lambda s:arb(Fr(s).numerator)/Fr(s).denominator
SMIN,US=float(Fr(A.smin)),q2(A.switch); Y0F=Fr(17,64); Y0=q2(Y0F)
def lo(x): return float(x.lower())-abs(float(x.lower()))*3e-16-1e-300
def hi(x): return float(x.upper())+abs(float(x.upper()))*3e-16+1e-300
def mx(a,b): return a.max(b)
def job(typ,r1,r2,y1,y2,e0,lam,nu,v,tol,nlev):
    """constants of one box: W = trial operator |0><1|, U >= U*; F = trial operator a, U <= U*"""
    R1,R2,Y1,Y2,e,l,n,V=[arb(x) for x in (r1,r2,y1,y2,e0,lam,nu,v)]; pi=arb.pi(); sc=r1==0
    assert 0<v<=1 and 0<r2<=.5 and 0<=y1<y2<=1 and e0>0 and lam>0
    f=R2.root(3); t=f*f                                        # scaled variables p = rho^(1/3) q in the box that contains rho = 0
    kb=6*Y2*R2*R2/US; Gu=R2-R2*R2*(1-Y2)                       # upper bounds of k_2 and of G
    if typ=='W':
        q=Y2/V-2+V; b=mx(1+R1*q,1+R2*q); m=(4*Gu*Gu+9*kb).min(4*R2*R2); assert b.lower()>0 and nu>e0
        if sc: M0=(2*R2+R2*(V+Y2/V)+3*kb*b+m)/t; Mw=arb(1)
        else: M0=2*Gu+R2*(1-2*R1)*(V+Y2/V)+3*kb*b+m; Mw=(1-2*R1)**2-m
        z1,z2=1-2*R2,1-2*R1+3*kb
    else:
        assert Fr(y1)>=Y0F; q=(1-Y0)*V+(Y2-Y0)/V+2*Y0-2+US/3; assert q.lower()>0
        M0=R2*q/(t if sc else 1); Mw=arb(1); z1=z2=arb(1)
    g=(lambda x:(1-(f*x).cos())/(3*t)) if sc else (lambda x:(1-x.cos())/3)
    P=0.                                                       # beyond P one coordinate alone makes C_p < c_0
    if sc:
        assert e0*float(t.upper())<2/3
        while not (g(arb(P)).lower()>e.upper()): P+=.02
        assert f*arb(P)<pi and 2*float((1/(3*t)).lower())>e0
    else:
        assert e0<=1
        while P<3.14 and not (g(arb(P)).lower()>e.upper()): P+=.02
        if P>=3.13: P=None
    PP=pi if P is None else arb(P); K=2**nlev; rows=[]
    for i in range(K+1):
        x=PP*i/K; x2=PP*(i+1)/K
        if sc: OL=g(x);OU=x*x/6;W=((f*x).sin()/f)**2; mean=(1-((f*x2).sin()-(f*x).sin())/(f*(x2-x)))/(3*t)
        else: OL=OU=g(x);W=x.sin()**2; mean=(1-(x2.sin()-x.sin())/(x2-x))/3
        if P is None and i==K: W=arb(0)
        rows.append('%.17g %.17g %.17g %.17g %.17g'%(max(0.,lo(OL)),hi(OU),max(0.,lo(W)),hi(OL),max(0.,lo(mean))))
    h=PP/K; vol=(h/pi)**3; I=lambda x:'%.17g %.17g'%(lo(x),hi(x))
    txt='%d %d %.6g\n'%(nlev,1 if typ=='F' else 0,tol)+'\n'.join(I(x) for x in (e,l,n,z1,z2,M0,Mw,vol,h))+'\n'+'\n'.join(rows)+'\n'
    def fin(J):                                                # the other terms are affine in rho and in y: worst corner of the box
        J=arb(J); L=arb(0) if typ=='F' else 12*n/US
        if sc: T=e-(1-Y1)*f-3*l/4-L*Y2*R2-J
        else:
            T=None
            for r in (R1,R2):
                for y in (Y1,Y2): c=e-(1-y)*r-3*l/4*(1-r*(1-y))-L*y*r; T=c if T is None else T.min(c)
            T=T-J/R1
        return float((T/e).lower())
    return txt,fin
def cover(boxes,ylo):
    """exact test that the boxes cover (0,1/2] x [ylo,1]"""
    if not boxes: return False
    ev=sorted({Fr(b[0]) for b in boxes}|{Fr(b[1]) for b in boxes})
    if ev[0]!=0 or ev[-1]!=Fr(1,2): return False
    for a,c in zip(ev,ev[1:]):
        x=Fr(ylo)
        for p,q in sorted((Fr(b[2]),Fr(b[3])) for b in boxes if Fr(b[0])<=a and Fr(b[1])>=c):
            if p<=x: x=max(x,q)
        if x<1: return False
    return True
def energy():
    """smallest value over (0,1/2] of the constant y_0(rho) of the product state with p_2 = rho^2 (1-rho)/10, at U = U*"""
    n=4000; tau=arb(1)/10; s=(2*tau).sqrt(); m=arb(9)
    for i in range(n):
        r=(arb(i)/(2*n)).union(arb(i+1)/(2*n)); W=1-r+3*tau*r*r*(1-r)+2*r*(1-r)*s
        m=m.min((1-r)*(2*s+3*tau*r-2*tau*W-US*tau/6))
    return m
class Kernel:
    def __init__(self):
        self.d=tempfile.mkdtemp(); exe=os.path.join(self.d,'kernel')
        subprocess.check_call([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-o',exe,os.path.join(HERE,'cert_a.cpp')])
        self.p=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); self.cells=0
    def value(self,t,b,q,nl):
        txt,fin=job(t,*b[:8],q*b[5]*(b[0] if b[0]>0 else 1),nl); self.p.stdin.write(txt); self.p.stdin.flush(); a=self.p.stdout.readline().split()
        self.cells+=int(a[2]); return fin(max(float(a[0]),float(a[1])))
    def close(self): self.p.stdin.close(); self.p.wait(); shutil.rmtree(self.d)
def prove(k,t,b,depth):
    """list of accepted boxes (value) or None"""
    v=k.value(t,b,5e-7,7)
    if v<SMIN and v>SMIN-.0055: v=max(v,k.value(t,b,1e-7,8))
    if v>=SMIN: return [v]
    if depth==0: return None
    r1,r2,y1,y2=b[:4]; rm,ym=(r1+r2)/2,(y1+y2)/2; P=b[4:]
    cut=[[[r1,rm,y1,y2]+P,[rm,r2,y1,y2]+P],[[r1,r2,y1,ym]+P,[r1,r2,ym,y2]+P]]
    if r1==0: c=cut[1]
    else: c=max(cut,key=lambda c:min(k.value(t,x,5e-6,6) for x in c))
    out=[]
    for x in c:
        s=prove(k,t,x,depth-1)
        if s is None: return None
        out+=s
    return out
if __name__=='__main__':
    ok=True; bx=[(l.split()[0],[float(x) for x in l.split()[1:9]]) for l in open(A.file) if l[0] in 'WF']
    if 0<=A.drop<len(bx): del bx[A.drop]
    if 'energy' in parts:
        y0=energy(); good=bool(y0>Y0); ok&=good; print('product state: y_0 >= %.5f, needed %.5f: %s'%(float(y0.lower())-1e-6,float(Y0F),'ok' if good else 'FAIL'),flush=True)
    if 'cover' in parts:
        for t,yl in (('W',Fr(0)),('F',Y0F)):
            s=[b for u,b in bx if u==t]; c=cover(s,yl); ok&=c; print('boxes',t,len(s),'cover (0,1/2] x [%s,1]: %s'%(yl,c),flush=True)
    if 'boxes' in parts:
        k=Kernel(); worst={'W':9.,'F':9.}; num={'W':0,'F':0}; bad=0
        for i,(t,b) in enumerate(bx):
            if i%PN!=PI-1: continue
            s=prove(k,t,b,A.depth)
            if s is None: bad+=1; print('REFUSED',t,*['%.6g'%x for x in b[:4]],flush=True); continue
            worst[t]=min([worst[t]]+s); num[t]+=len(s)
        k.close(); ok&=bad==0
        for t in 'WF': print('scheme',t,'boxes after division',num[t],'smallest value %.6f'%(worst[t]-1e-9))
        print('refused',bad,'cells',k.cells)
    print('RESULT cert_a',*parts,'' if PN==1 else 'part '+A.part,'OK' if ok else 'FAIL')
