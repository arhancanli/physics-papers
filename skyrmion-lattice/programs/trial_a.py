"""Program A for the trial lattices m = N/|N| (ball arithmetic, Arb): bounds for A = mean of |grad m|^2/2, B = -mean of m.curl m (both at
period 1), C = mean of 1-m3, and the charge per cell; trapezoidal sums on n x n points plus an aliasing bound from the strip |Im u|,|Im v| <= sigma.
usage: python3 trial_a.py RESULTDIR FIELD ..."""
import json,os,sys
from flint import arb,ctx
ctx.prec=80; HERE=os.path.dirname(os.path.abspath(__file__))
pi=arb.pi(); r3=arb(3).sqrt()
def run(o,n):
    ns=o['shells']; d={}
    for i in range(-9,10):
        for j in range(-9,10):
            q=i*i+j*j-i*j
            if q: d.setdefault(q,[]).append((i,j))
    V=[]  # half of the vectors (k,-k give equal terms)
    for s,q in enumerate(sorted(d)[:ns]):
        for i,j in d[q]:
            if (i,j)>(0,0): V.append((i,j,arb(2*o['c'][s+1])/10**7,arb(2*o['d'][s])/10**7))
    c0=arb(o['c'][0])/10**7; cs=[(2*pi*arb(m)/n).cos() for m in range(n)]; sn=[(2*pi*arb(m)/n).sin() for m in range(n)]
    W=[]
    for i,j,c,dd in V:
        kx=arb(i); ky=arb(2*j-i)/r3; t=2*pi
        W.append((i,j,c,-dd*ky,dd*kx,-c*kx*t,-c*ky*t,-dd*ky*kx*t,-dd*ky*ky*t,dd*kx*kx*t,dd*kx*ky*t))
    SA=arb(0);SB=arb(0);SC=arb(0);SQ=arb(0);dmin=None; z=arb(0)
    for a in range(n//2+1):
        w=1 if a in (0,n//2) else 2
        for b in range(n):
            N3=c0;N1=z;N2=z;x3=z;y3=z;x1=z;y1=z;x2=z;y2=z
            for i,j,c,e1,e2,g3x,g3y,g1x,g1y,g2x,g2y in W:
                k=(i*a+j*b)%n; C=cs[k];S=sn[k]
                N3+=c*C;N1+=e1*S;N2+=e2*S;x3+=g3x*S;y3+=g3y*S;x1+=g1x*C;y1+=g1y*C;x2+=g2x*C;y2+=g2y*C
            D=N1*N1+N2*N2+N3*N3
            if not D>0: return dict(h=o['h'],refused='N = 0 is not excluded at a grid point')
            Tx=N1*x1+N2*x2+N3*x3; Ty=N1*y1+N2*y2+N3*y3
            G=x1*x1+x2*x2+x3*x3+y1*y1+y2*y2+y3*y3; r=D.sqrt()
            SA+=w*(G*D-Tx*Tx-Ty*Ty)/(D*D); SB+=w*(N1*y3-N2*x3+N3*(x2-y1))/D; SC+=w*(1-N3/r)
            SQ+=w*(N1*(x2*y3-x3*y2)+N2*(x3*y1-x1*y3)+N3*(x1*y2-x2*y1))/(D*r)
            l=float(D.lower()); dmin=l if dmin is None else min(dmin,l)
    M=n*n; A=SA/(2*M);B=-SB/M;C=SC/M;Qq=SQ/M/(4*pi)*r3/2
    # minimum of |N| on the real torus: every point is within 1/(2n) of a grid point in u and in v
    lip=[sum((abs(t[c])*2*pi*(abs(i)+abs(j)) for (i,j,*_),t in zip(V,W)),z) for c in (3,4,2)]
    nmin=arb(dmin).sqrt()-((lip[0]**2+lip[1]**2+lip[2]**2).sqrt())/(2*n)
    best=None
    for sg in [arb(k)/1000 for k in range(3,40)]:
        ex=[(2*pi*sg*(abs(i)+abs(j))).exp() for i,j,*_ in V]
        de=[sum((abs(t[c])*(e-1) for e,t in zip(ex,W)),z) for c in (3,4,2)]; dl=(de[0]**2+de[1]**2+de[2]**2).sqrt()
        Dm=(nmin-dl)**2-2*dl*dl
        if not (nmin>dl and Dm>0): break
        H=[sum((abs(t[c])*e for e,t in zip(ex,W)),z) for c in (3,4,2)]; H[2]+=abs(c0)
        g=[sum((abs(t[c])*e for e,t in zip(ex,W)),z) for c in range(5,11)] # x3 y3 x1 y1 x2 y2
        G=sum((x*x for x in g),z); hh=H[0]**2+H[1]**2+H[2]**2
        MA=G/(2*Dm)+hh*G/(2*Dm*Dm); MB=(H[0]*g[1]+H[1]*g[0]+H[2]*(g[4]+g[3]))/Dm; MC=1+H[2]/Dm.sqrt(); MQ=(hh.sqrt()*G)/(Dm*Dm.sqrt())
        qq=(-2*pi*sg*n).exp(); al=((1+qq)/(1-qq))**2-1
        if best is None or al*MA<best[0]: best=(al*MA,al*MB,al*MC,al*MQ,sg)
    if best is None: return dict(h=o['h'],refused='min |N| > 0 is not proved: lower bound %.3f'%float(nmin.lower()))
    e=[arb(0,float(x.upper())*1.0000001) for x in best[:4]]
    A+=e[0];B+=e[1];C+=e[2];Qq+=e[3]
    Au=int(float((A*10**9).upper()))+2; Bl=int(float((B*10**9).lower()))-2; Cu=int(float((C*10**9).upper()))+2
    qi=next((k for k in range(-3,4) if abs(Qq-k)<arb('0.5')),None)   # an integer known up to less than 1/2
    return dict(h=o['h'],A_up=Au,B_lo=Bl,C_up=Cu,Q=qi,err=float(e[0].upper()),nmin=float(nmin.lower()),sigma=float(best[4]),n=n)
if __name__=="__main__":
    out=sys.argv[1]; good=True; T={o['h']:o for o in json.load(open(HERE+'/trials.json'))['lattice']}
    for h in sys.argv[2:]:
        o=T[h]; r=run(o,o['n_a']); json.dump(r,open(out+'/trial_a_%s.json'%h,'w')); good=good and r.get('Q')==-1
        print('h=%s n=%d A<=%.9f B>=%.9f C<=%.9f charge %s, aliasing error of A %.1e, |N|>=%.3f, sigma=%.3f'%(h,r['n'],r['A_up']/1e9,r['B_lo']/1e9,r['C_up']/1e9,r['Q'],r['err'],r['nmin'],r['sigma']),flush=True)
    print('RESULT trial_a',' '.join(sys.argv[2:]),'OK' if good else 'FAIL')
