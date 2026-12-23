"""Controls: statements that are false or out of reach must be refused, and for the right reason.  usage: python3 controls.py RESULTDIR
(RESULTDIR holds the results of the other programs)"""
import copy,json,os,sys,random
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import lower_a,lower_b,trial_a,trial_b
sys_argv=sys.argv[:]; D=sys.argv[1]; good=True; R=json.load(open(HERE+'/certificates.json')); T={o['h']:o for o in json.load(open(HERE+'/trials.json'))['lattice']}
def say(name,ok,text):
    global good; good=good and ok; print(('refused as it must be: ' if ok else 'CONTROL FAILED: ')+name+': '+text,flush=True)
J=json.load(open(D+'/tables.json')); E={}
for j,(A,B,C,_) in J['trials'].items(): E[j]=(lambda h,A=A,B=B,C=C,k=(12**.5 if ' ' in j else 1.):(h*C-B*B/(4*A))/k)
sm={r[0]:r for r in J['small']}
u=min(f(.1) for f in E.values()); say('trial lattices at h = 0.1',u>sm[.1][3],'best trial energy %.6f, above the spiral, whose energy is at most %.6f'%(u,sm[.1][3]))
u=min(f(.81) for f in E.values()); say('trial lattices at h = 0.81',u>0,'best trial energy %+.6f, above the saturated state with energy 0; by the certificate at h = 0.802 no state is below 0 there'%u)
o=copy.deepcopy(next(o for o in R if o['zero'])); o['h']='0.79'; a=lower_a.check(o); b=lower_b.check(o); bb,l,_,_=lower_b.build(o); rw=lower_b.raw(bb,l,.79,0.,True,random.Random(1),20000)
say('"no state below 0" at h = 0.79',not a[0] and not b[0] and rw<0,'program A: polynomial has %s; program B refuses; raw value %.1e at a random point; the trial lattice has energy %.6f there'%(a[3],rw,min(f(.79) for f in E.values())))
o=copy.deepcopy(next(o for o in R if o['h']=='0.60' and o['ell']=='0')); c0=o['c']; o['c']=-68000; a=lower_a.check(o); b=lower_b.check(o); say('lower bound -0.068 at h = 0.6',not a[0] and not b[0],'both programs refuse (program A: %s); the trial lattice has energy %.6f, and the certified bound is %.6f'%(a[3],min(f(.6) for f in E.values()),c0/1e6))
o['c']=c0; o['b'][3]+=5*10**7; a=lower_a.check(o); b=lower_b.check(o); say('certificate at h = 0.6 with one coefficient of b changed by 0.05',not a[0] and not b[0],'both programs refuse (program A: %s)'%a[3])
def both(o): r=trial_a.run(o,240); s=trial_b.run(o,256); return r,s
o=copy.deepcopy(T['0.6']); o['d']=[-x for x in o['d']]; r,s=both(o); say('lattice h = 0.6 with the opposite sense of rotation',r['B_lo']<0 and s['B'][1]<0,'B = %.4f and %.4f is negative, so no positive period lowers the energy'%(r['B_lo']/1e9,s['B'][0]))
o=copy.deepcopy(T['0.6']); val=lambda o:o['c'][0]+sum(c*n for c,n in zip(o['c'][1:],MULT)); 
sh={}
for i in range(-9,10):
    for j in range(-9,10):
        if (i,j)!=(0,0): sh[i*i-i*j+j*j]=sh.get(i*i-i*j+j*j,0)+1
MULT=[sh[k] for k in sorted(sh)][:12]; v=val(o); o['c'][0]-=v; r,s=both(o); say('lattice h = 0.6 with c_0 changed so that N = 0 at the centre',('refused' in r) and ('refused' in s),'program A: %s; program B: %s'%(r.get('refused'),s.get('refused')))
o=copy.deepcopy(T['0.6']); o['c'][0]-=2*v; o['c'][0]+=5*10**6; r=trial_a.run(o,480); s=trial_b.run(o,512); A,B,C=s['A'][1],s['B'][0],s['C'][1]; e=.6*C-B*B/(4*A); sp=next(x for x in J['table'] if x[0]==.6)[6]
say('lattice h = 0.6 with c_0 raised beyond that',r['Q']==0 and abs(s['Q'][0])<.1 and e>sp,'charge 0 in both programs; energy %.6f, above e_sp = %.6f, as Theorem A demands'%(e,sp))
print('RESULT controls','OK' if good else 'FAIL')
