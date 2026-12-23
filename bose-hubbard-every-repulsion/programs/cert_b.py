# Program B.  Proves Proposition "Certificate" with its own boxes, multipliers and method of summation.
# Constants of a box: ball arithmetic (Arb) on 12 pieces of the interval in rho.  Sums over cells in p: cert_b.cpp (midpoint rule with interval second derivatives).
# usage: cert_b.py [--file boxes_b.txt] [--smin 21/2000] [--switch 43/2] [--drop i]
import sys,os,subprocess,time,argparse,tempfile,shutil
from fractions import Fraction as Fr
from flint import arb,ctx
HERE=os.path.dirname(os.path.abspath(__file__)); ap=argparse.ArgumentParser()
ap.add_argument('--file',default=os.path.join(HERE,'boxes_b.txt')); ap.add_argument('--smin',default='21/2000'); ap.add_argument('--switch',default='43/2'); ap.add_argument('--drop',type=int,default=-1)
AR=ap.parse_args()
ctx.prec=100
FN,SMIN,US=AR.file,float(Fr(AR.smin)),arb(Fr(AR.switch).numerator)/Fr(AR.switch).denominator
PI=arb.pi(); Y0=arb(17)/64; NP=12
def dlo(x): f=float(x.lower()); return f-abs(f)*5e-16-1e-300
def dhi(x): f=float(x.upper()); return f+abs(f)*5e-16+1e-300
def smax(l):
    r=l[0]
    for t in l[1:]: r=r.max(t)
    return arb(r.upper())
def smin_(l):
    r=l[0]
    for t in l[1:]: r=r.min(t)
    return arb(r.lower())
def consts(t,r1,r2,y1,y2,e0,la,nu,v):
    a1,a2,Y1,Y2,E,La,Nu,Vv=map(arb,(r1,r2,y1,y2,e0,la,nu,v)); sc=(r1==0); assert 0<v<=1 and 0<r2<=.5 and 0<=y1<y2<=1 and e0>0 and la>0
    M0=[];Mw=[]
    for i in range(NP):
        r=(a1+(a2-a1)*i/NP).union(a1+(a2-a1)*(i+1)/NP)
        if i==0 and sc: r=arb(0).union(a2/NP)
        c=r.root(3) if not (sc and i==0) else arb(0).union((a2/NP).root(3)*(1+arb(2)**-60))
        s=c*c if sc else arb(1); rs=c if sc else r      # rs = r/s ; r^2/s = r*rs
        if t=='F': M0.append(rs*(Y2/Vv-Y0*(1-Vv)**2/Vv-2+Vv+US/3))
        else:
            k=6*Y2*r*r/US; ks=6*Y2*r*rs/US; B=1+r*(Y2/Vv-2+Vv); G=r-r*r*(1-Y2); Gs=rs-r*rs*(1-Y2)
            assert B.lower()>=0
            ms=(4*G*Gs+9*ks).min(4*r*rs); m=(4*G*G+9*k).min(4*r*r)
            M0.append((1-2*r)*rs*(Vv+Y2/Vv)+3*ks*B+2*Gs+ms); Mw.append((1-2*r)**2-m)
    M0=smax(M0); Mw=arb(1) if (sc or t=='F') else smax(Mw)
    if t=='F': assert M0.lower()>0 and Fr(y1)>=Fr(17,64); z=(arb(1),arb(1))
    else: assert nu>e0; z=(1-2*a2, 1-2*a1+3*6*Y2*a2*a2/US)
    c=[]
    for r in (a1,a2):
        for y in (Y1,Y2): c.append(E-(1-y)*(r.root(3) if sc and r!=0 else (arb(0) if sc else r))-3*La/4*(1-r*(1-y))-(0 if t=='F' else 2*Nu*6*y*r/US))
    # box with rho=0: the terms are not affine in rho; every term at its worst end
    if sc: c=[E-(1-Y1)*a2.root(3)-3*La/4-(0 if t=='F' else 2*Nu*6*Y2*a2/US)]
    return sc,E,La,Nu,z,M0,Mw,smin_(c)
def tables(n,P,f,exact_pi):
    rows=[]
    for i in range(2*n+1):
        x=P*i/(2*n); s=(f*x).sin(); c=(f*x).cos()
        if exact_pi and i==2*n: s=arb(0); c=arb(-1)
        rows.append('%.17g %.17g %.17g %.17g %.17g %.17g'%(max(0.,dlo(s)),max(0.,dhi(s)),dlo(c),dhi(c),max(0.,dlo(x)),dhi(x)))
    return rows
def cover(bx,ylo):
    ev=sorted({b[0] for b in bx}|{b[1] for b in bx}); 
    if ev[0]!=0 or ev[-1]!=Fr(1,2): return False
    for a,c in zip(ev,ev[1:]):
        x=ylo
        for p,q in sorted((b[2],b[3]) for b in bx if b[0]<=a and b[1]>=c):
            if p<=x<q: x=q
        if x<1: return False
    return True
def trial():   # product state p2=rho^2(1-rho)/10: (<a>^2-U p2/6-rho(1-rho))/rho^2, with sqrt(1+t)>=1
    n=3000; m=[]; t=arb(1)/10
    for i in range(n):
        r=(arb(i)/(2*n)).union(arb(i+1)/(2*n)); A=1-r+3*t*r*r*(1-r)+2*r*(1-r)*(2*t).sqrt(); m.append((1-r)*(3*t*r+2*(2*t).sqrt()-2*t*A-US*t/6))
    return smin_(m)
def main():
    y0=trial(); good=bool(y0.lower()>Y0.upper()); print('product state: y_0 >= %.5f, needed %.5f:'%(float(y0.lower())-1e-6,float(Y0.lower())),'ok' if good else 'FAIL',flush=True)
    ok=good; B=[]
    for l in open(FN):
        w=l.split(); B.append((w[0],[float(q) for q in w[1:9]],float(w[9]) if len(w)>9 else None))
    if 0<=AR.drop<len(B): del B[AR.drop]
    for t,yl in (('W',Fr(0)),('F',Fr(17,64))):
        s=[tuple(Fr(q) for q in b[:4]) for tt,b,_ in B if tt==t]
        c=bool(s) and cover(s,yl); ok&=c; print('boxes',t,len(s),'cover (0,1/2] x [%s,1]: %s'%(yl,c),flush=True)
    d=tempfile.mkdtemp(); exe=os.path.join(d,'kernel'); subprocess.check_call([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-o',exe,os.path.join(HERE,'cert_b.cpp')])
    k=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); w={}; bad=0; cells=0; n_=0
    for i,(t,b,_) in enumerate(B):
        b=list(b)
        sc,E,La,Nu,z,M0,Mw,cst=consts(t,*b); f=arb(b[1]).root(3) if sc else arb(1)
        if sc: assert (E*f*f).upper()<arb(2)/3 and (Mw.lower()>0) 
        else: assert E.upper()<=1
        o1=lambda x:(1-(f*x).cos())/(3*f*f); P=None; x=0.
        while float((f*arb(x)).upper())<3.13:
            if o1(arb(x)).lower()>E.upper(): P=arb(x);break
            x+=.03125
        ex=P is None; assert not(sc and ex)
        if ex: P=PI
        best=-9
        for n,q in ((64,2e-5),(128,3e-6),(128,6e-7),(256,1.5e-7)):
            tol=q*b[4]*(1 if sc else b[0]); iv=lambda x:'%.17g %.17g'%(dlo(x),dhi(x)); vol=(P/n/PI)**3
            k.stdin.write('%d %d %d %.6g\n'%(n,1 if t=='F' else 0,1 if sc else 0,tol)+'\n'.join(iv(x) for x in (E,La,Nu,z[0],z[1],M0,Mw,f,P/n,vol))+'\n'+'\n'.join(tables(n,P,f,ex))+'\n'); k.stdin.flush()
            a=k.stdout.readline().split(); Ju=arb(max(float(a[0]),float(a[1]))); cells+=int(a[2]); T=(cst-(Ju if sc else Ju/arb(b[0])))/E; best=max(best,float(T.lower()))
            if best>=SMIN: break
        w[t]=min(w.get(t,9),best); n_+=1
        if best<SMIN: bad+=1; print('REFUSED',t,*['%.6g'%x for x in b[:4]],'value %.5f'%best,flush=True)
    k.stdin.close(); k.wait(); shutil.rmtree(d); ok&=bad==0
    for t in 'WF': print('scheme',t,'smallest value %.6f'%(w.get(t,9)-1e-9))
    print('boxes',n_,'refused',bad,'cells',cells); print('RESULT cert_b','OK' if ok else 'FAIL')
main()
