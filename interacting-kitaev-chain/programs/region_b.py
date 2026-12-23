# Program B for the box certificate, written separately from region_a.py.  usage: region_b.py [controls]
# Fixed-point integers only (units 2^-60).  exp(D_0 h) is tabulated on all 2^11 configurations of the window {-5..5} with integer exponentials and
# then expanded by an exact integer Walsh transform.  Errors: every tabulated value is within 2^-52, so every coefficient is within 2^-52 and
# every sum of at most 2^11 moduli within 2^-41; the slack SL = 2^-36 is added against us in each of the few places where such sums enter.
import json, os, sys, time
from fractions import Fraction as Fr
import numpy as np
S=60; ONE=1<<S; SL=Fr(1,1<<36); W=11; n=1<<W; C=5
def exp_fix(x,bits=110):                            # integer E with |E/2^S - exp(x)| <= 2^-S for |x| <= 5, by Taylor series in integers
    neg=x<0; X=(abs(x).numerator<<bits)//abs(x).denominator; t=s=1<<bits
    for k in range(1,80): t=(t*X>>bits)//k; s+=t
    return ((1<<(2*bits))//s if neg else s)>>(bits-S)
AM=1300; HI=np.array([exp_fix(Fr(a,2048)) for a in range(-AM*8,AM*8+1)],dtype=object); LO=np.array([exp_fix(Fr(b,1<<23)) for b in range(4096)],dtype=object)
sp=1-2*((np.arange(n)[:,None]>>np.arange(W))&1)     # sp[x,i]: spin at i-5 in configuration x
sets=[a for a in range(1,64) if a&1 and bin(a).count('1')%2==0]
BAS=np.stack([sum(np.prod(sp[:,[C-i+j for j in range(6) if a>>j&1]],axis=1) for i in range(6) if a>>i&1) for a in sets],1)      # sum of the translates through 0
cls=np.array([0]+[a//(a&-a) for a in range(1,n)]); order=np.argsort(cls,kind='stable'); first=np.r_[0,np.flatnonzero(np.diff(cls[order]))+1]; names=cls[order][first]
def walsh(v):                                       # columns = boxes
    m=1
    while m<n:
        v=v.reshape((-1,2,m)+v.shape[1:] if v.shape[0]==n else v.shape); a,b=v[:,0],v[:,1]; v=np.stack([a+b,a-b],1); v=v.reshape((n,)+v.shape[3:]); m*=2
    return v
def evaluate(bs):
    K=-(BAS@np.array([b[8] for b in bs]).T); assert abs(K).max()<AM*8*4096-4096                 # D_0 h = K/2^23
    c=walsh(HI[(K>>12)+AM*8]*LO[K&4095]>>S); out=[]                                             # c/(2^11 2^60) = coefficients of exp(D_0 h)
    U=Fr(1,n<<S); win=np.arange(n)
    for j,b in enumerate(bs):
        g,l,k,dg,dl,dk,y=[Fr(x) for x in b[:7]]; u=c[:,j]; kd=k.denominator; f=(kd*u-k.numerator*u[win^((1<<C-1)|(1<<C+1))]); V=U/kd
        r=f[0]*V; tot=abs(f).sum()*V; q=tot-abs(r); cl=np.add.reduceat(f[order],first); w=Fr(0)
        for A,z in zip(names,cl):
            if A: w+=abs(z*V+(g if A==3 else 0)-(l if A==5 else 0))
        e=dk*(abs(u).sum()*U+SL); a=r-q-e-2*SL; B=tot+e+2*SL; w+=dg+dl+e+SL; N=Fr(exp_fix(y),ONE)+Fr(1,ONE)-1
        out.append(2*(a-B*N) if y>0 and y*a>=w+B*(N-y) and a>B*N else None)
    return out
def strips(bs,axes_other,top):                      # for every cell of the grid of box ends in the other variables the g-intervals must cover [0, top]
    iv=lambda b,i:(Fr(b[i])-Fr(b[i+3]),Fr(b[i])+Fr(b[i+3])); X=[[iv(b,i) for i in range(3)] for b in bs]; cells=[()]
    for i,(lo,hi) in axes_other:
        e=sorted({v for x in X for v in x[i]}|{lo,hi}); e=[v for v in e if lo<=v<=hi]; cells=[c+((i,u,v),) for c in cells for u,v in zip(e,e[1:])]
    for c in cells:
        x=0
        for lo,hi in sorted(b[0] for b in X if all(b[i][0]<=u and v<=b[i][1] for i,u,v in c)):
            if lo>x: break
            x=max(x,hi)
        if x<top(c): return False
    return True
COV={'B1':lambda bs: strips(bs,[(1,(Fr(0),Fr(5,32)))],lambda c:Fr(27,50)+Fr(9,5)*c[0][2]),'B2':lambda bs: strips(bs,[(1,(Fr(0),Fr(1,8))),(2,(Fr(-1,32),Fr(1,32)))],lambda c:Fr(1,2))}
fl=lambda x: int(x*10**5)/1e5
if __name__=='__main__':
    t=time.time(); D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'boxes.json'))); good=True
    if 'controls' in sys.argv:
        b=max(D['B1'],key=lambda b:b[0]); lam=list(b); lam[1]=b[1]+.05; y=list(b); y[6]=b[6]/2; z=evaluate([b,lam,y])
        print('the box itself: gap %.5f'%fl(z[0]) if z[0] else 'the box itself fails'); good&=z[0] is not None
        for name,x in (('interaction lam larger by 0.05, same trial function',z[1]),('radius y halved',z[2])): print('control, %s: %s'%(name,'REFUSED, condition (box) fails' if x is None else 'accepted')); good&=x is None
        x=COV['B1']([a for a in D['B1'] if a is not b]); print('control, one box removed: area covered',x); good&=not x
    else:
        for k,name in (('B1','kappa=0, 0<=lam<=5/32, 0<=g<=0.54+1.8 lam'),('B2','|kappa|<=1/32, 0<=lam<=1/8, 0<=g<=1/2')):
            z=sum((evaluate(D[k][i:i+100]) for i in range(0,len(D[k]),100)),[]); ok=None not in z; cv=COV[k](D[k]); good&=ok and cv
            sub=[x for x,b in zip(z,D[k]) if ok and Fr(b[0])-Fr(b[3])<Fr(1,4) and Fr(b[1])-Fr(b[4])<Fr(1,8)]
            print('%s: %s, %d boxes, all conditions hold %s, area covered %s, smallest gap %.5f; on g<=1/4, lam<=1/8: %.5f  (%.0f s)'%(k,name,len(z),ok,cv,fl(min(z)) if ok else 0,fl(min(sub)) if ok else 0,time.time()-t),flush=True)
    print('RESULT region_b%s %s'%(' controls' if 'controls' in sys.argv else '','OK' if good else 'FAIL')); sys.exit(not good)
