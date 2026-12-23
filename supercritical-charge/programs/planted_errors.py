"""Test of the tests: an error is planted in a temporary copy of the programs. The control named with it must then report a failure of its
own (a line FAILED with the given words); a crash or a pass is an error here."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,shutil,subprocess,tempfile,glob
C='controls.py'; T='p1_stirling_test.py'; G='glue.py'
PLANT=[
 ("edge step evaluated below the critical charge",[(C,"('169.69','169.72')","('169.69','169.695')")],[C,'edge'],"is negative above"),
 ("wrong sign of Phi",[('core2.py',"return w.log()*(-I)","return w.log()*I")],[C,'edge'],"is negative above"),
 ("range of program 1 starts above the critical charge",[('p1_res.py',"169.70645,169.70648","169.70647,169.70648")],[C,'edge'],"range of program 1, 1sA"),
 ("wrong centre of a critical charge",[(C,"'169.70646057'","'169.70746057'")],[C,'zcr'],"shifted by 0:"),
 ("interval that is not shifted where it should be",[(C,"for sh in ('0','0.001','-0.001')","for sh in ('0','0.000001','-0.001')")],[C,'zcr'],"shifted by 0.000001"),
 ("a small nucleus instead of the point nucleus",[(C,"('N','0')","('N','0.02')")],[C,'point'],"point nucleus"),
 ("charge without a zero of G where one is expected",[(C,"BEYOND=300","BEYOND=193")],[C,'sea'],"Z=193"),
 ("sign test of program 1 removed",[('p1_res.py',"assert not (lv+PZ*hz<0 or (hv is not None and hv-PZ*hz>0)),'no zero'","pass"),('p1_res.py',"if not lv-PZ*hz>0: return None","pass"),('p1_res.py',"if not atedge and not hv+PZ*hz<0: return None","pass")],[C,'box1'],"shifted by 0.01: accepted"),
 ("program 1 refuses without a reason",[('p1_res.py',"assert not (lv+PZ*hz<0 or (hv is not None and hv-PZ*hz>0)),'no zero'","pass")],[C,'box1'],"shifted by 0.01: refused, no reason"),
 ("sign test of program 2 removed",[('p2_all.py',"assert not (s0-arb(Dr.upper())*h>0 or s0+arb(Dr.upper())*h<0),'no zero'","pass"),('p2_all.py',"assert s0-arb(Dr.lower())*h<0 and s0+arb(Dr.lower())*h>0,'sign'","pass")],[C,'box2'],"shifted by 0.01: accepted"),
 ("energy interval that is not shifted where it should be",[(C,"SHIFT=(0,0.01,-0.01)","SHIFT=(0,0.00001,-0.01)")],[C,'box1','box2'],"shifted by 1e-05: accepted"),
 ("pole in place of its mirror point",[(C,"Q=P.conjugate()","Q=P")],[C,'mirror'],"mirror point (it belongs to the other sheet): accepted"),
 ("uncorrected bound of |w| back in program 1",[('core2.py',"(lo*lo if lo>0 else arb(0))","lo*lo")],[T,'control'],"RESULT failures 3"),
 ("one box missing in a list",[('logs/p1/1sA_03.boxes',None,None)],[G],"gaps 1"),
]
bad=0; print("START",flush=True)
for nm,edits,cmd,want in PLANT:
    with tempfile.TemporaryDirectory() as D:
        for f in glob.glob(HERE+'/*.py'): shutil.copy(f,D)
        if cmd[0]==G: shutil.copytree(HERE+'/logs',D+'/logs')
        for f,a,b in edits:
            s=open(D+'/'+f).read()
            if a is None: l=s.splitlines(True); del l[len(l)//2]; s=''.join(l)
            else: assert s.count(a)==1,(f,a); s=s.replace(a,b)
            open(D+'/'+f,'w').write(s)
        o=subprocess.run([sys.executable,'-B',D+'/'+cmd[0]]+cmd[1:],capture_output=True,text=True).stdout.splitlines()
    hit=[l for l in o if want in l and (cmd[0]!=C or l.startswith('FAILED'))]; res=[l for l in o if l.startswith('RESULT')]
    ok=bool(hit) and bool(res) and not res[0].startswith('RESULT failures 0'); bad+=not ok
    print(f"{'ok      ' if ok else 'FAILED  '}{nm}: {' '.join(cmd)} reports: {(hit or ['nothing'])[0][:150]} | {(res or ['no result'])[0][:60]}",flush=True)
print(f"RESULT failures {bad} of {len(PLANT)} planted errors")
