"""run.py PART : runs one part, writes its complete output to OUT/PART.log and prints the RESULT lines. OUT (default: verify-out) is the only folder that is written to.
1, 2 = program 1, 2; op = the inequality for all fields (large matrices), rest = strain, residuals, sizes, fold; check_ = the further check program.
Every step has an expected verdict; the controls (shift, rough, wrongq, noborder) are wrong on purpose and must be refused."""
import sys,os,json,subprocess,time
import numpy as np
H=os.path.dirname(os.path.abspath(__file__));D=os.path.join(H,'..','data','');O=os.path.abspath(os.environ.get('OUT','verify-out'));os.makedirs(O,exist_ok=True)
os.environ.update(OUT=O,LIM=os.environ.get('LIM','1200'));M=json.load(open(D+'fold.json'));A=(M['kappa'],M['c2'],M['ratio2'],9);k='check/'
def cfg(name,**kw):
    c=dict(M);c.update(sol=D+'fold.npz',Y=os.path.join(O,name+'_Y.npy'));c.update(kw);p=os.path.join(O,name+'.json');json.dump(c,open(p,'w'));return p
def changed(name,f):
    d=dict(np.load(D+'fold.npz'));f(d);p=os.path.join(O,name+'.npz');np.savez(p,**d);return p
def shift(d): d['p']=d['p'].copy();d['p'][2]+=1e-3                    # R0 moved by 0.001
def rough(d): d['x']=np.where(abs(d['x'])>2e-6,d['x'],0.)            # small coefficients of u0 dropped
def steps(part):
    """list of (program, arguments, verdicts expected in the RESULT lines)"""
    e1,b1,e2,b2='one/prog1.py','one/prog1b.py','two/prog2.py','two/prog2b.py'
    if part=='op1': c=cfg(part);return [(e1,['prep',c],['prep']),(e1,['op',c],['OK'])]
    if part=='rest1': c=cfg(part);return [(b1,[x,c],['OK']) for x in ('strain','data','final')]
    if part=='op2': return [(e2,[cfg(part),*A],['OK'])]
    if part=='rest2': c=cfg(part);return [(b2,['strain',c,*A],['OK']),(b2,['data',c,*A],['OK']),(b2,['final',c,*A,M['s0']],['OK'])]
    if part=='cross': return [('cross.py',[cfg(part)],['OK'])]
    if part=='noborder1': c=cfg(part,theta=0.);return [(e1,['prep',c],['prep']),(e1,['op',c],['FAIL'])]
    if part=='noborder2': return [(e2,[cfg(part),*A,'nodefl'],['FAIL'])]
    if part=='wrongq2': return [(e2,[cfg(part),*A,'wrongq'],['FAIL'])]
    if part=='shift1': c=cfg(part,sol=changed(part,shift));return [(b1,['data',c],['OK']),(b1,['final',c],['FAIL'])]
    if part=='rough2': c=cfg(part,sol=changed(part,rough));return [(b2,['data',c,*A],['OK']),(b2,['final',c,*A,M['s0']],['FAIL'])]
    if part=='check_final': return [(k+'final.py',[],['OK'])]
    if part=='check_data': return [(k+'fields.py',['data',x],['data']) for x in 'ABC']+[(k+'fields.py',['l2'],['l2'])]
    if part=='check_strain': return [(k+'strain.py',[],['OK'])]
    if part=='check_tests': return [(k+'small.py',[],['OK']),(k+'rounding.py',[],['OK'])]
    if part in ('check_op','check_op420'): L='420' if '420' in part else '372';return [(k+'op.py',[x,'.05','60',L],[y]) for x,y in (('prep','prep'),('check','OK'))]
    if part in ('check_noborder','check_wrongq'): return [(k+'op.py',[x,'.05','60','372','nodefl' if 'border' in part else 'wrongq'],[y]) for x,y in (('prep','prep'),('check','FAIL'))]
    if part=='check_fold': return [(k+'fields.py',['fold',20,31,64],['fold'])]
    if part=='branches': return [(k+'fields.py',['branch',15,23,50],['branches'])]
    raise SystemExit('FAILED: unknown part '+part)
part=sys.argv[1];t0=time.time();ok=True
with open(os.path.join(O,part+'.log'),'w') as log:
    for prog,args,want in steps(part):
        r=subprocess.run([sys.executable,'-B',os.path.join(H,prog)]+[str(a) for a in args],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);log.write('## %s %s\n'%(prog,' '.join(os.path.basename(str(a)) for a in args))+r.stdout.replace(O,'OUT'));log.flush()
        res=[x for x in r.stdout.split('\n') if x.startswith('RESULT')];good=r.returncode==0 and len(res)==len(want) and all(w in x for w,x in zip(want,res)) and not any('STOP' in x for x in res)
        ok&=good;print('\n'.join('   '+x[:200].replace(O,'OUT') for x in res) if res else '   '+prog,flush=True)
        if not good: print('   UNEXPECTED: %s, exit code %d\n%s'%(prog,r.returncode,r.stdout[-1200:]));break
    log.write('PART %s %s\n'%(part,'OK' if ok else 'FAIL'))
print('PART %s %s (%.0f s)'%(part,'OK' if ok else 'FAIL',time.time()-t0),flush=True);sys.exit(0 if ok else 1)
