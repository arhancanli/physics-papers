"""Program B for the trial lattices m = N/|N|: own outward-rounded interval arrays, another grid, m differentiated directly
(d m = (d N - m (m.d N))/|N|), own aliasing bound with cosh and sinh for each component.  usage: python3 trial_b.py RESULTDIR FIELD ..."""
import json,os,sys,numpy as np,mpmath as mp
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from interval import I
inf=np.inf
mp.mp.dps=40
def J(x): v=float(x); return I(np.nextafter(v,-inf),np.nextafter(v,inf))      # x is an mpf good to 1e-35
def run(o,n):
    S={}
    for i in range(-9,10):
        for j in range(-9,10):
            if (i,j)!=(0,0): S.setdefault(i*i-i*j+j*j,[]).append((i,j))
    keys=sorted(S)[:o['shells']]; a,b=np.meshgrid(np.arange(n),np.arange(n),indexing='ij')
    ct=[J(mp.cospi(mp.mpf(2*m)/n)) for m in range(n)]; st=[J(mp.sinpi(mp.mpf(2*m)/n)) for m in range(n)]
    cl,ch,sl,sh=[np.array(v) for v in ([x.l for x in ct],[x.h for x in ct],[x.l for x in st],[x.h for x in st])]
    N=[I(np.zeros((n,n))) for _ in range(3)]; DX=[I(np.zeros((n,n))) for _ in range(3)]; DY=[I(np.zeros((n,n))) for _ in range(3)]
    N[2]=N[2]+J(mp.mpf(o['c'][0])/10**7); terms=[]
    for q,c,d in zip(keys,o['c'][1:],o['d']):
        for i,j in S[q]:
            c_=mp.mpf(c)/10**7; d_=mp.mpf(d)/10**7; ky=mp.mpf(2*j-i)/mp.sqrt(3); t=2*mp.pi
            terms.append((abs(i)+abs(j),abs(d_*ky),abs(d_*i),abs(c_),abs(t*i),abs(t*ky)))
            if (i,j)<(0,0): continue
            m=(i*a+j*b)%n; C=I(cl[m],ch[m]); Z=I(sl[m],sh[m])
            for comp,amp,kind in ((0,-d_*ky,'s'),(1,d_*i,'s'),(2,c_,'c')):
                amp=2*amp
                if kind=='s': N[comp]=N[comp]+J(amp)*Z; DX[comp]=DX[comp]+J(amp*t*i)*C; DY[comp]=DY[comp]+J(amp*t*ky)*C
                else: N[comp]=N[comp]+J(amp)*C; DX[comp]=DX[comp]+J(-amp*t*i)*Z; DY[comp]=DY[comp]+J(-amp*t*ky)*Z
    D=N[0].sq()+N[1].sq()+N[2].sq()
    if not np.all(D.l>0): return dict(h=o['h'],refused='N = 0 is not excluded at a grid point')
    R=D.sqrt(); Ri=R.inv(); m=[x*Ri for x in N]
    def dm(P): s=m[0]*P[0]+m[1]*P[1]+m[2]*P[2]; return [(P[k]-m[k]*s)*Ri for k in range(3)]
    mx,my=dm(DX),dm(DY); inv=I(1./(n*n)*(1-1e-15),1./(n*n)*(1+1e-15))
    A=(sum((x.sq() for x in mx+my),I(0.))).sum()*inv*.5
    E=(m[0]*my[2]-m[1]*mx[2]+m[2]*(mx[1]-my[0])).sum()*inv
    Cc=(1-m[2]).sum()*inv
    q=(m[0]*(mx[1]*my[2]-mx[2]*my[1])+m[1]*(mx[2]*my[0]-mx[0]*my[2])+m[2]*(mx[0]*my[1]-mx[1]*my[0])).sum()*inv
    # aliasing: |f_k|<=M exp(-2 pi s(|k1|+|k2|)); sum over k in n Z^2\{0}
    nm=mp.mpf(float(np.min(R.l)))*(1-mp.mpf(10)**-14); L=[mp.fsum(T[c]*2*mp.pi*T[0] for T in terms) for c in (1,2,3)]; nm-=mp.sqrt(sum(x*x for x in L))/(2*n)
    best=None
    for k in range(2,60):
        s=mp.mpf(k)/1500; y=lambda T:2*mp.pi*s*T[0]
        # |cos(x+iy)-cos x|,|sin(x+iy)-sin x| <= (cosh y-1)+sinh y
        dl=mp.sqrt(sum(mp.fsum(T[c]*(mp.cosh(y(T))-1+mp.sinh(y(T))) for T in terms)**2 for c in (1,2,3)))
        D0=nm**2-2*nm*dl-dl**2
        if nm<=dl or D0<=0: break
        up=[mp.fsum(T[c]*mp.cosh(y(T)) for T in terms) for c in (1,2,3)]; up[2]+=abs(mp.mpf(o['c'][0]))/10**7
        G2=mp.fsum(mp.fsum(T[c]*T[g]*mp.cosh(y(T)) for T in terms)**2 for c in (1,2,3) for g in (4,5)); n2=sum(x*x for x in up)
        M=G2/(2*D0)*(1+n2/D0); e=mp.exp(-2*mp.pi*s*n); al=4*e/(1-e)**2*(1+e*e+e)   # >= ((1+e)/(1-e))^2-1 = 4e/(1-e)^2
        Mb=2*mp.sqrt(n2*G2)/D0; Mc=1+mp.sqrt(n2/D0); Mq=mp.sqrt(n2)*G2/D0**mp.mpf(1.5)
        if best is None or al*M<best[0]: best=(al*M,al*Mb,al*Mc,al*Mq,s)
    if best is None: return dict(h=o['h'],refused='min |N| > 0 is not proved: lower bound %.3f'%float(nm))
    F=lambda x:float(x)*(1+1e-12)+1e-300
    lo=lambda x,e:float(np.nextafter(float(x)-F(e),-inf)); hi=lambda x,e:float(np.nextafter(float(x)+F(e),inf))
    r=dict(h=o['h'],A=[lo(A.l,best[0]),hi(A.h,best[0])],B=[lo(-E.h,best[1]),hi(-E.l,best[1])],C=[lo(Cc.l,best[2]),hi(Cc.h,best[2])],Q=[(float(q.l)-F(best[3]))*.0689161-1e-5,(float(q.h)+F(best[3]))*.0689161+1e-5],n=n)   # sqrt(3)/(8 pi)=0.06891611
    return r
if __name__=="__main__":
    out=sys.argv[1]; good=True; T={o['h']:o for o in json.load(open(HERE+'/trials.json'))['lattice']}
    for h in sys.argv[2:]:
        o=T[h]; r=run(o,o['n_b']); json.dump(r,open(out+'/trial_b_%s.json'%h,'w')); good=good and -1.4<r['Q'][0] and r['Q'][1]<-.6
        print('h=%s n=%d A in [%.9f, %.9f] B in [%.9f, %.9f] C in [%.9f, %.9f] charge in [%.4f, %.4f]'%((h,r['n'])+tuple(r['A']+r['B']+r['C']+r['Q'])),flush=True)
    print('RESULT trial_b',' '.join(sys.argv[2:]),'OK' if good else 'FAIL')
