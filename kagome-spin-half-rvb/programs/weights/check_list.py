"""check_list.py [T] WEIGHTS.. : the finite list of inequalities (a) to (f) of the replacement lemma (line A), or with T the inequalities of Appendix A (lines B, C). Runs two programs for each file; all values must be >= 0."""
import sys,os,subprocess
H=os.path.dirname(os.path.abspath(__file__)); a=sys.argv[1:]; T=a[0]=='T'; good=True
for f in a[1:] if T else a:
    for p in (('ineqT.py','ineqR.py') if T else ('ineq.py','lemma3b.py','lemma3s.py')):
        o=subprocess.run([sys.executable,'-B',os.path.join(H,p),f],capture_output=True,text=True).stdout; print(o[:1500])
        if p[:4]=='ineq': good&=o.count('ALL >= 0: True')==1 and 'False' not in o
        else: good&=len(o)>0 and 'False' not in o
print('RESULT list',' '.join(a),'all >= 0' if good else 'NOT all >= 0')
