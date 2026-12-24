"""run_part.py PART : one part of the replay; writes only below OUT. Classes C = SSS, AAS, ASA, SAA (signs under shift-reflection, their product, inversion).
MAKE_C finds the matrix S (a witness, not trusted) and writes the parameter file; OP1_C, OP2_C = the operator check by the two programs; DATA1, DATA2 = strain, residuals, existence, counts (need the OP parts for the meaning, not for the run);
T0_C, SGN_C, KAP_C = controls that must be refused; Q1 = the part of DATA1 for the existence and the counts in the classes SSS and AAS, without the strain bound (the quick stage)."""
import sys,os,json,subprocess,shutil
H=os.path.dirname(os.path.abspath(__file__));O=os.environ.get('OUT','.');os.makedirs(O,exist_ok=True);part=sys.argv[1];os.environ['LIM']=os.environ.get('LIM','9000');j=os.path.join
D=H if os.path.exists(j(H,'sol.npz')) else j(H,'..','data')
OV=dict(SSS=[8.7146696045e-03],ASA=[2.1139535722e-03,1.8516835405e-03],SAA=[1.4896743017e-03,2.0756672756e-03],AAS=[]);MU=dict(SSS=[-7.791502565382],ASA=[0.,1.547421775894],SAA=[0.,2.366033737493],AAS=[])
def base(c,**kw):
    d=dict(cls=c,sol=j(D,'sol.npz'),eig=j(D,'eig_%s.npz'%c),cut=[14,17,32],Lam=310.,theta=[float(round(25/x)) for x in OV[c]],mu=MU[c],kappa=.008,eta=.008,delta=1.,s=[.7054,.05,6.4988,-11.1464,5.2559],smax=1.37,Sg=3.0,pad=8,S=j(O,'S_%s.npy'%c),out=j(O,c),slack=.004);d.update(kw);return d
def put(name,d): p=j(O,name+'.json');json.dump(d,open(p,'w'));return p
def run(*a):
    r=subprocess.run([sys.executable,'-B',j(H,a[0])]+[str(t) for t in a[1:]],cwd=H,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);t=r.stdout.strip().split('\n');print('\n'.join(t[-14:]),flush=True);return [x for x in t if x.startswith('RESULT')]
good=lambda l,k=1:len(l)==k and all(' OK' in x and 'FAIL' not in x and 'STOP' not in x for x in l)
kind,_,c=part.partition('_');ok=False
if kind=='MAKE':
    import numpy as np
    last=None
    for Lam,slack in ((310.,.004),(310.,.002),(370.,.004),(370.,.001)):
        d=base(c,Lam=Lam,slack=slack);p=put('cfg_'+c,d);tag=j(O,'m_'+c)
        if Lam!=last: run('p1.py','mat',p,tag);last=Lam
        r=run('ric.py',tag,d['kappa'],d['eta'],slack,d['S'])
        if r and r[-1].startswith('RESULT riccati saved') and np.isfinite(np.load(d['S'])).all():
            r=run('p1.py','op',p);ok=good(r,2)
            if ok: break
    for f in os.listdir(O):
        if f.startswith('m_'+c+'_'): os.remove(j(O,f))
elif kind=='OP1': ok=good(run('p1.py','op',j(O,'cfg_%s.json'%c)),2)
elif kind=='OP2': ok=good(run('p2.py',j(O,'cfg_%s.json'%c)),2)
elif kind in ('T0','SGN','KAP'):
    d=json.load(open(j(O,'cfg_%s.json'%c)));d.update(dict(T0=dict(theta=[0. for _ in d['theta']]),SGN=dict(sign=-1.),KAP=dict(kappa=.045,eta=.045))[kind]);r=run('p1.py','op',put(part,d));ok=len(r)==2 and 'C1 FAIL' in r[1]      # a control is refused if the inequality (C1) fails; (C2) concerns G alone and does not see the change
elif kind in ('DATA1','DATA2','Q1'):
    k=kind[-1];q='p%sb.py'%k;ok=True;p0=put('data%s_SSS'%k,base('SSS'));ok&=kind=='Q1' or good(run(q,'strain',p0));ok&=good(run(q,'solution',p0))
    for c in ('SSS',) if kind=='Q1' else ('SSS','ASA','SAA'): ok&=good(run(q,'data',put('data%s_%s'%(k,c),base(c))))
    ok=ok and good(run(q,'exist',p0));r=json.load(open(j(O,'SSS_r%s.json'%k)))['r']*1.0001 if ok else 0.
    for c in (('SSS','AAS') if kind=='Q1' else ('SSS','AAS','ASA','SAA')) if ok else ():
        if c!='SSS': [shutil.copy(j(O,'SSS_%s%s.json'%(n,k)),j(O,'%s_%s%s.json'%(c,n,k))) for n in ('sol','r')]
        ok&=good(run(q,'count',put('data%s_%s'%(k,c),base(c,r=r))))
else: raise SystemExit('unknown part')
print('RESULT part %s %s'%(part,'OK' if ok else 'FAIL'));sys.exit(0 if ok else 1)
