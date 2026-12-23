"""Puts the certified numbers together, in exact rational arithmetic and with directed rounding.
L(h): lower bound for all states (chords of the certificates with ell = 0).   U(h): smallest trial energy, h C - B^2/(4 A) with fixed A, B, C.
S(h): lower bound for the energy e_sp of the best one-dimensional state.   usage: python3 tables.py RESULTDIR"""
import json,math,os,sys
from fractions import Fraction as F
import numpy as np
from flint import arb,acb,fmpq,ctx
ctx.prec=80; D=sys.argv[1]; HERE=os.path.dirname(os.path.abspath(__file__)); J=lambda n:json.load(open(os.path.join(D,n)))
dn=lambda x,k=6:math.floor(x*10**k)/10**k; up=lambda x,k=6:math.ceil(x*10**k)/10**k
S3=(F(34641016151,10**10),F(34641016152,10**10)); assert S3[0]**2<12<S3[1]**2        # sqrt(12)
a,b=J('lower_a.json'),J('lower_b.json'); assert a==b and len(a)==74 and all(r[3] for r in a)
L={F(0):F(-1,2)}; EL={}                                                            # L(0) = -1/2 is Theorem A at h = 0
for h,l,c,_ in a:
    if l=='0': L[F(h)]=F(c,10**6)
    else: EL.setdefault(F(h),{})[F(l)]=F(c,10**6)
hs=sorted(L)
def Lc(h):
    i=max(k for k,x in enumerate(hs) if x<=h)
    if hs[i]==h: return L[h]
    x,y=hs[i],hs[i+1]; return L[x]+(L[y]-L[x])*(h-x)/(y-x)
T={}; src=json.load(open(HERE+'/trials.json'))
for o in src['lattice']:
    r1,r2=J('trial_a_%s.json'%o['h']),J('trial_b_%s.json'%o['h']); assert r1['Q']==-1 and -1.4<r2['Q'][0] and r2['Q'][1]<-.6
    A=max(F(r1['A_up'],10**9),F(r2['A'][1])); B=min(F(r1['B_lo'],10**9),F(r2['B'][0])); C=max(F(r1['C_up'],10**9),F(r2['C'][1])); assert A-F(r2['A'][0])<A/1000
    T[o['h']]=(C,B*B/(4*A),A,B)
for o in src['disc']:                                                              # disc of radius R in the hexagonal cell of area sqrt(12) R^2
    r1,r2=J('disc_a_%s.json'%o['h']),J('disc_b_%s.json'%o['h']); A,B,C=max(F(r1['A']),F(r2['A'])),min(F(r1['B']),F(r2['B'])),max(F(r1['C']),F(r2['C']))
    T['disc '+o['h']]=(C/S3[0],B*B/(4*A)/S3[1],A,B)
U=lambda j,h:h*T[j][0]-T[j][1]
def S(h):
    """rational lower and upper bound for e_sp(h), 0 < h < pi^2/16: |e_sp| <= x if and only if int_0^pi sqrt(4 h sin^2(t/2)+2x) dt >= pi"""
    if h>=F(6168502751,10**10): return F(0),F(0)
    s2=np.sin((np.arange(2000)+.5)*math.pi/4000)**2; f=lambda x:math.pi/2000*np.sqrt(4*float(h)*s2+2*x).sum(); lo,hi=0.,.6         # floating point, to find x
    for _ in range(50):
        m=.5*(lo+hi); lo,hi=(lo,m) if f(m)>=math.pi else (m,hi)
    H=arb(fmpq(h.numerator,h.denominator)); I=lambda k:acb.integral(lambda t,an:(4*H*(t/2).sin()**2+2*arb(fmpq(k,10**7))).sqrt(analytic=an),0,acb.pi()).real
    k=math.ceil(hi*1e7); m=k-1                                                      # two checks of the lower bound: ball integration, left Riemann sum
    while not I(k)>arb.pi(): k+=1
    while not I(m)<arb.pi(): m-=1
    while not math.pi/len(SQ)*np.sqrt(4*float(h)*SQ+2e-7*k).sum()>math.pi*(1+1e-10): k+=1
    assert k-m<=9; return F(-k,10**7),F(-m,10**7)
SQ=np.sin(np.arange(4*10**6)*math.pi/(8*10**6))**2
out=dict(trials={},table=[],small=[],intervals=[],charge=[],claims={})
print('trials: lattice optimised at the field h_j; energy U_j(h) = h*C_j - B_j^2/(4 A_j)')
for j,t in T.items():
    per=2*float(t[2]/t[3])*(1 if ' ' not in j else 2); out['trials'][j]=[up(t[2],9),dn(t[3],9),up(t[0] if ' ' not in j else t[0]*S3[0],9),round(per,3)]; print('  h_j=%-9s A<=%.9f B>=%.9f C<=%.9f period %.3f'%((j,)+tuple(out['trials'][j])))
# 1. trial below every one-dimensional state (e_sp is concave, U_j affine: the end points of a piece suffice)
g=[F('0.225'),F('0.2275'),F('0.23'),F('0.2325'),F('0.235')]+[F(24+k,100) for k in range(39)]; Sg={h:S(h)[0] for h in g}; pc=[]
for x,y in zip(g,g[1:]): pc.append((x,y,max(min(Sg[x]-U(j,x),Sg[y]-U(j,y)) for j in T)))
first=min(x for i,(x,y,m) in enumerate(pc) if all(q[2]>0 for q in pc[i:])); mar=dn(min(m for x,y,m in pc if x>=first)); u8=min(U(j,F('0.8')) for j in T)
print('trial below every one-dimensional state on [%s, 0.62], margin at least %.6f'%(float(first),mar)); print('trial energy at h = 0.8: %.6f (it increases with h, so it is negative for all h <= 0.8)'%up(u8)); assert u8<0 and first==F('0.2325') and mar>0
out['claims'].update(first=float(first),margin=mar,U08=up(u8))
# 2. the table and the uniform bounds
print('  h      L(h)       U(h)       lattice    U-L       (U-L)/|L|   e_sp >=    -(1-h)^2/2')
for h in [x for x in hs if F('0.24')<=x<=F('0.8')]:
    j=min(T,key=lambda j:U(j,h)); u=U(j,h); e=Sg.get(h) if h in Sg else S(h)[0]; r=[float(h),dn(L[h]),up(u),j,up(u-L[h]),up(100*(u-L[h])/-L[h],2),dn(e),float(-(1-h)**2/2)]
    out['table'].append(r); print('%.3f %10.6f %10.6f  %-9s %9.6f %7.2f %% %10.6f %10.6f'%tuple(r))
for h in [x for x in hs if 0<x<F('0.24')]:
    s=S(h); r=[float(h),dn(L[h]),dn(s[0]),up(s[1]),up(100*(s[1]-L[h])/-L[h],2)]; out['small'].append(r); print('%.2f L=%.6f, e_sp in [%.6f, %.6f], (e_sp-L)/|L| <= %.2f %%'%tuple(r))
P=[first]+[x for x in hs if first<x<=F('0.8')]
for x,y in zip(P,P[1:]):                                                             # U_j - L is affine and U_j/L monotone on the piece
    k,j=min((max((U(j,x)-Lc(x))/-Lc(x),(U(j,y)-Lc(y))/-Lc(y)),j) for j in T); d=min(max(U(j,x)-Lc(x),U(j,y)-Lc(y)) for j in T); out['intervals'].append([float(x),float(y),up(d),up(100*k,2)])
print('uniform bounds on pieces:',' '.join('[%g,%g]: %.6f, %.2f %%;'%tuple(r) for r in out['intervals']))
for x,y in ((.2325,.36),(.36,.74),(.74,.78),(.74,.80),(.78,.80)):
    I=[r for r in out['intervals'] if r[0]>=x and r[1]<=y]; v=[max(r[2] for r in I),max(r[3] for r in I)]; out['claims']['%g-%g'%(x,y)]=v; print('on [%g,%g]: U-L <= %.6f, (U-L)/|L| <= %.2f %%'%(x,y,*v))
low=[float(h) for h in hs[1:] if L[h]<-(1-h)**2/2]; print('certified values below the elementary bound -(1-h)^2/2 only at h =',low); out['claims']['below_cone']=low
for h in hs:
    if F('0.24')<=h<=F('0.34'): print('h=%.2f  margin to e_sp %.6f, uncertainty U-L %.6f'%(float(h),float(S(h)[0]-min(U(j,h) for j in T)),float(min(U(j,h) for j in T)-L[h])))
# 3. charge density of states with energy at most U(h): E >= c + 4 pi ell q
pi=(F(31415926535,10**10),F(31415926536,10**10))
for h in sorted(EL):
    j=min(T,key=lambda j:U(j,h)); u=U(j,h); per=2*T[j][2]/T[j][3]; q0=-1/(float(per)**2*3**.5/2)
    hi,lh,ch=min(((u-c)/(4*pi[1]*l),l,c) for l,c in EL[h].items() if l>0); lo,ll,cl=max(((u-c)/(4*pi[0]*l),l,c) for l,c in EL[h].items() if l<0); assert u-ch<0<u-cl
    r=[float(h),up(u),dn(lo),up(hi),round(q0,6),float(ll),float(cl),float(lh),float(ch)]; out['charge'].append(r); print('h=%.2f: E <= %.6f implies %.6f <= q <= %.6f; trial lattice %.6f; from (ell,c) = (%g, %.6f) and (%g, %.6f)'%tuple(r))
json.dump(out,open(D+'/tables.json','w'),indent=0); print('RESULT tables OK')
