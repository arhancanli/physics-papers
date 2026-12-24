"""run.py PART : runs one part, writes its complete output to OUT/PART.log and prints the RESULT lines. OUT (default: verify-out) is the only folder that is written to. C = SSS, AAS, ASA, SAA.
MAKE_C : program 1 finds the witness S for the class C and checks (C1), (C2) with all rounding bounds;  OP2_C : the same check by program 2 with the same S
DATA1, DATA2 : strain, residuals, existence, counts in all four classes by program 1, program 2;  Q1 : the part of DATA1 for the existence and the counts in SSS and AAS, without the strain bound
T0_C (nothing deflated), SGN_AAS (-S), KAP_AAS (kappa = eta = 0.045) : controls that must be refused
ALGEBRA : check program: determinant identity on random matrices, the four classes, final constants;  CHECKRES : its strain bound and residuals
CHECK_AAS, CHECK_ASA : (C1), (C2) by the check program;  CHECKT0_ASA : its control without deflation;  SPEC_C : growth rates in the class C, floating point, not proved"""
import sys,os,subprocess,time
H=os.path.dirname(os.path.abspath(__file__));O=os.path.abspath(os.environ.get('OUT','verify-out'));os.makedirs(O,exist_ok=True);os.environ.update(OUT=O,LIM=os.environ.get('LIM','1200'))
part=sys.argv[1];kind,_,c=part.partition('_');k='check/';own=kind in ('MAKE','OP2','DATA1','DATA2','Q1','T0','SGN','KAP');t0=time.time()
if own: steps=[('run_part.py',[part],'RESULT part %s OK'%part)]
elif part=='ALGEBRA': steps=[(k+'algebra.py',[],'failures 0'),(k+'classes.py',[],'RESULT classes OK'),(k+'flow.py',[],'RESULT flow'),(k+'const.py',[],'RESULT const SAA')]
elif part=='CHECKRES': steps=[(k+'strain.py',[],'strain OK')]+[(k+'res.py',[x],'RESULT') for x in ('FLOW','SSS','ASA','SAA')]
elif kind in ('CHECK','CHECKT0'):
    os.environ['XTH0']='1' if kind=='CHECKT0' else ''
    steps=[(k+'cone.py',['pre',c],'C2 %s OK'%c),(k+'cone.py',['tail',c,0,99],'done'),(k+'cone.py',['fin',c],'C1 %s %s'%(c,'FAIL' if kind=='CHECKT0' else 'OK'))]
elif kind=='SPEC':
    if c!='ASA': os.environ.update(XR='1e-6',XT='1e-4')
    steps=[(k+'spec.py',[c,dict(SSS=.5,AAS=3,ASA=.7,SAA=.7)[c],230 if c=='ASA' else 330],'RESULT spectrum')]
else: raise SystemExit('FAILED: unknown part '+part)
ok=True
with open(os.path.join(O,part+'.log'),'w') as log:
    for prog,args,want in steps:
        r=subprocess.run([sys.executable,'-B',os.path.join(H,prog)]+[str(a) for a in args],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);t=r.stdout.replace(O,'OUT');log.write('## %s %s\n'%(prog,' '.join(str(a) for a in args))+t);log.flush()
        res=[x for x in t.split('\n') if x.startswith('RESULT')];good=r.returncode==0 and want in t and 'STOP' not in t and not (prog.endswith('const.py') and 'FAIL' in t);ok&=good
        print('\n'.join('   '+x[:200] for x in res) if res else '   '+prog+' '+' '.join(map(str,args)),flush=True)
        if not good: print('   UNEXPECTED: %s, exit code %d\n%s'%(prog,r.returncode,t[-1200:]));break
    log.write('PART %s %s\n'%(part,'OK' if ok else 'FAIL'))
print('PART %s %s (%.0f s)'%(part,'OK' if ok else 'FAIL',time.time()-t0),flush=True);sys.exit(0 if ok else 1)
