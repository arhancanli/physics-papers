"""run.py PART : runs one part, writes its complete output to OUT/PART.log and prints the RESULT lines. OUT (default: verify-out) is the only folder that is written to.
E = existence of the flow, S = its spectrum; 1, 2 = program 1, 2; op = the inequality for all fields (large matrices), rest = strain, residuals, sizes, final inequality.
Every step has an expected verdict; the controls (names with theta0, sign, weak, kappa) are wrong on purpose and must be refused."""
import sys,os,json,subprocess,time
H=os.path.dirname(os.path.abspath(__file__));D=os.path.join(H,'..','data','');O=os.path.abspath(os.environ.get('OUT','verify-out'));os.makedirs(O,exist_ok=True)
os.environ.update(OUT=O,LIM=os.environ.get('LIM','1200'))
def cfg(kind,name,**kw):
    c=json.load(open(D+('existence.json' if kind=='E' else 'spectrum.json')));c.update(sol=D+'solution.npz')
    if kind=='E': c.update(low=D+'near_kernel.npz',Y=os.path.join(O,name+'_Y.npy'))
    else: c.update(eig=D+'modes.npz',S=D+'multiplier.npz',out=os.path.join(O,name))
    c.update(kw);p=os.path.join(O,name+'.json');json.dump(c,open(p,'w'));return p
e1='one/prog1.py';e1b='one/prog1b.py';s1='one/cone1.py';s1b='one/cone1b.py';e2='two/prog2.py';e2b='two/prog2b.py';s2='two/edge2.py';s2b='two/edge2b.py';a2=('.12','25','1.1','9');k='check/'
def steps(part):
    """list of (program, arguments, verdicts expected in the RESULT lines)"""
    E=lambda n,**kw:cfg('E',n,**kw);S=lambda n,**kw:cfg('S',n,**kw);three=lambda b,c,*a:[(b,[x,c,*a],['OK']) for x in ('strain','data','final')]
    if part=='E1op': c=E('E1');return [(e1,['prep',c],['prep']),(e1,['op',c],['OK'])]
    if part=='E1rest': return three(e1b,E('E1'))
    if part=='E2op': return [(e2,[E('E2'),*a2],['OK'])]
    if part=='E2rest': return three(e2b,E('E2'),*a2)
    if part=='S1op': return [(s1,['op',S('S1')],['C2 OK','C1 OK'])]
    if part=='S1rest': return three(s1b,S('S1'))
    if part=='S2op': return [(s2,[S('S2')],['C2 OK','C1 OK'])]
    if part=='S2rest': return three(s2b,S('S2'))
    if part=='E1wide': c=E('E1wide',Lam=413.6,kappa=.25);return [(e1,['prep',c],['prep']),(e1,['op',c],['OK'])]+three(e1b,c)
    if part=='E1theta0': c=E('E1theta0',theta=0.);return [(e1,['prep',c],['prep']),(e1,['op',c],['FAIL'])]
    if part=='E1weak': c=E('E1weak',c=1.);return [(e1,['prep',c],['prep']),(e1,['op',c],['FAIL'])]
    if part=='E2theta0': return [(e2,[E('E2theta0'),*a2,'nodefl'],['FAIL'])]
    if part=='S1theta0': return [(s1,['op',S(part,theta=0.)],['C2 OK','C1 FAIL'])]
    if part=='S1sign': return [(s1,['op',S(part,sign=-1.)],['C2 FAIL','C1 FAIL'])]
    if part=='S1kappa': return [(s1,['op',S(part,kappa=.02,eta=.02)],['C2 OK','C1 FAIL'])]
    if part=='S2theta0': return [(s2,[S(part,theta=0.)],['C2 OK','C1 FAIL'])]
    if part=='S2kappa': return [(s2,[S(part,kappa=.02,eta=.02)],['C2 OK','C1 FAIL'])]
    if part=='cross': return [('cross.py',[E('cross')],['OK'])]
    if part=='direct': c=S('direct');return [('one/direct.py',['390',c],['direct']),('one/direct.py',['440',c],['direct'])]
    if part=='make': n=os.path.join(O,'S_new.npy');c=S('make',S=n);q=json.load(open(D+'spectrum.json'));return [(s1,['mat',c,os.path.join(O,'m')],['matrices']),('one/make_multiplier.py',[os.path.join(O,'m'),q['kappa'],q['eta'],q['slack'],n],['saved']),(s1,['op',c],['C2 OK','C1 OK'])]
    if part=='algebra': return [(k+'algebra.py',[],['failures 0'])]
    if part=='checkE': return [(k+'data.py',['solution.npz'],[]),(k+'const.py',[],['OK']),(k+'op.py',['prep','.12','30','330.9'],['prep']),(k+'op.py',['check','.12','30','330.9'],['OK'])]
    count=lambda want:[(k+'spectrum.py',['pre'],['C2 OK','in-block']),(k+'spectrum.py',['tail','0','99'],[]),(k+'spectrum.py',['fin'],[want])]
    if part=='checkS': return count('C1 OK')+[(k+'spectrum.py',['strain'],['OK']),(k+'spectrum.py',['res'],['data'])]
    if part=='checkStheta0': os.environ['XTH']='0';return count('C1 FAIL')
    if part=='classes': return [(k+'spectrum.py',['spec2',f,l,i,s],['spectrum2']) for f,l in (('solution.npz','460'),('solution.npz','600'),('state_re400.npz','560')) for i,s in (('1','1'),('1','-1'),('-1','1'),('-1','-1'))]
    raise SystemExit('FAILED: unknown part '+part)
part=sys.argv[1];t0=time.time();ok=True
with open(os.path.join(O,part+'.log'),'w') as log:
    for prog,args,want in steps(part):
        r=subprocess.run([sys.executable,'-B',os.path.join(H,prog)]+[str(a) for a in args],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);log.write('## %s %s\n'%(prog,' '.join(os.path.basename(str(a)) for a in args))+r.stdout.replace(O,'OUT'));log.flush()
        res=[x for x in r.stdout.split('\n') if x.startswith('RESULT')];good=r.returncode==0 and len(res)==len(want) and all(w in x for w,x in zip(want,res)) and not any('STOP' in x for x in res)
        ok&=good;print('\n'.join('   '+x[:200].replace(O,'OUT') for x in res) if res else '   '+prog+' '+' '.join(args[:1]),flush=True)
        if not good: print('   UNEXPECTED: %s, exit code %d\n%s'%(prog,r.returncode,r.stdout[-1200:]));break
    log.write('PART %s %s\n'%(part,'OK' if ok else 'FAIL'))
print('PART %s %s (%.0f s)'%(part,'OK' if ok else 'FAIL',time.time()-t0),flush=True);sys.exit(0 if ok else 1)
