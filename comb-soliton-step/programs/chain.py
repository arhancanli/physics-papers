# joins all certified pieces: coverage, same solution at every junction (uniqueness balls), signs; prints the numbers of the theorem
import sys, os, json, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import step as S
from arc import glue
def ev(U,t): return U[0]+t*U[1]+t*t*U[2]
def d2(a,b): m=max(len(a),len(b)); a=np.concatenate([a,np.zeros(m-len(a))]); b=np.concatenate([b,np.zeros(m-len(b))]); return 2*S.l1(a-b)*(1+1e-9)+1e-13
P={}
NM=os.environ.get('NAMES','C D E A B F').split(); NK=os.environ.get('NECK','data/hopf_neck.npz'); AR=os.environ.get('ARC','fold')
for x in NM:
    q=np.load('data/sweep_%s.npz'%x); L=[json.loads(l) for l in open('logs/sweep_%s.jsonl'%x)]
    U=q['U']; key={float(z):i for i,z in enumerate(q['z0'])}; assert len(key)==len(q['h']) and float(q['z0'][0])==L[0]['z0'] and float(q['z0'][-1])==L[-1]['z0']
    P[x]=[dict(z0=t['z0'],h=t['h'],r=t['r'],R=t['R'],L=t,U=U[key[t['z0']]] if t['z0'] in key else None) for t in L]
    for z,i in key.items(): t=[t for t in L if t['z0']==z][0]; assert t['h']==float(q['h'][i]) and t['r']==float(q['r'][i])
    for i in range(1,len(L)):                      # junctions: exact ends; distance recomputed where both polynomials are stored, else the value of the sweep
        a,b=P[x][i-1],P[x][i]; assert a['z0']+a['h']==b['z0']-b['h'] and L[i]['glue']<=b['R'],(x,i)
        if a['U'] is not None and b['U'] is not None: assert d2(ev(a['U'],a['h']),ev(b['U'],-b['h']))+a['r']<=b['R'],(x,i)
def join(a,b,z):       # both contain z
    ok=abs(z-a['z0'])<=a['h'] and abs(z-b['z0'])<=b['h']; g=d2(ev(a['U'],z-a['z0']),ev(b['U'],z-b['z0']))+a['r']; return ok and g<=b['R'],g,b['R']
q=np.load(NK); H=dict(z0=float(q['z0'][0]),h=float(q['h'][0]),r=float(q['r'][0]),R=float(q['R'][0]),U=q['U'][0]); eta=float(q['eta'])
def find(x,z): return [p for p in P[x] if abs(z-p['z0'])<=p['h']][0]
J=[]; e=lambda p: p['z0']+p['h']
J.append(('C-D',)+join(P[NM[0]][-1],P[NM[1]][0],e(P[NM[0]][-1])))
zl=e(P[NM[1]][-1]); J.append(('D-neck',)+join(P[NM[1]][-1],H,zl)); assert abs(zl-H['z0'])<=eta
zr=P[NM[2]][0]['z0']-P[NM[2]][0]['h']; J.append(('neck-E',)+join(H,P[NM[2]][0],zr)); assert abs(zr-H['z0'])<=eta
for a,b in zip(NM[2:],NM[3:]):
    z=P[b][0]['z0']-P[b][0]['h']; J.append((a+'-'+b,)+join(find(a,z),P[b][0],z))
q=np.load('data/arc_%s.npz'%AR); A=[json.loads(l) for l in open('logs/arc_%s.jsonl'%AR)]; o=[dict(U=q['U'][i],Z=q['Z'][i],h=float(q['h'][i]),r=float(q['r'][i]),R=float(q['R'][i]),t=q['t'][i]) for i in range(len(q['h']))]
z=e(P[NM[-1]][-1]); g=glue(z,ev(P[NM[-1]][-1]['U'],P[NM[-1]][-1]['h']),P[NM[-1]][-1]['r'],o[0]); J.append(('F-arc',bool(g[3]),g[2],o[0]['R']))
for i in range(1,len(o)):
    a=o[i-1]; h=a['h']/2; g=glue(a['Z'][0]+h*a['Z'][1]+h*h*a['Z'][2],ev(a['U'],h),a['r'],o[i]); assert g[3],i
# direction of the curve: zeta rises before the fold and falls after it (certified at the two ends of the used part of each patch); at the junctions between the
# patches around the fold the bounds for zeta' exclude 0 and have the same sign in the old and in the new arc parameter
at=lambda x,s: x['z0']+s*x['z1']+s*s*x['z2']
for i,x in enumerate(A): assert x['sign']==0 or -x['sign']*(at(x,x['h']/2)-at(x,x['s_in']))>10*x['r'],i
nk=[x for x in A if x['sign']==0]
for x,y in zip(nk,nk[1:]): p,q_=x['neck']['d_out'],y['neck']['d_in']; assert p*q_>0 and abs(p)>x['neck']['e1'] and abs(q_)>y['neck']['e1']
assert nk[0]['neck']['d_in']>nk[0]['neck']['e1'] and nk[-1]['neck']['d_out']<-nk[-1]['neck']['e1']
print('direction: zeta rises on',sum(x['sign']<0 for x in A),'patches, falls on',sum(x['sign']>0 for x in A),'; same direction of the parameters at the',len(nk)-1,'junctions between the',len(nk),'patches around the fold')
for x in J: print(x)
sg={x:sorted({p['L']['sign'] for p in P[x]}) for x in P}; print('signs',sg,'arc',[A[0]['sign'],A[-1]['sign']],'d Re/dz',q and np.load(NK)['d1'])
# explicit rates on the stable side
T=[(p['z0']-p['h'],p['z0']+p['h'],min(-p['L']['even']['up'],p['L']['odd']['c'])) for x in NM[2:] for p in P[x]]+[(x['z0']-x['h']/2*abs(x['z1'])-x['h']**2/4*abs(x['z2'])-x['r'],x['z0']+x['h']/2*abs(x['z1'])+x['h']**2/4*abs(x['z2'])+x['r'],min(-x['even']['up'],x['odd']['c'])) for x in A if x['sign']<0]
for c in (.01,.05,.1,.25,.4,.5,.6):
    b=[t for t in T if t[2]<c]; mz=float(os.environ.get('ZMID','8')); lo=[t for t in b if t[1]<mz]; hi=[t for t in b if t[0]>=mz]; print('rate >=',c,'for z in [%.4f, %.4f]'%(max([t[1] for t in lo]+[0]),min([t[0] for t in hi]+[99])))
ok=all(x[1] for x in J) and all(sg[x]==[1] for x in NM[:2]) and all(sg[x]==[-1] for x in NM[2:])
print('RESULT chain','PASS' if ok else 'FAIL','patches',sum(len(v) for v in P.values())+1+len(o),'pulse for z in [%.6f, fold]'%(P[NM[0]][0]['z0']-P[NM[0]][0]['h']),'zH in [%.7f,%.7f]'%(zl,zr),'max r %.1e'%max([p['r'] for v in P.values() for p in v]+[x['r'] for x in o]))
