"""allowed_check.py : runs allowed.py and allowed2.py and reads every line: the lists of Lemma 6.1 (iv) must have no clash, the controls must have some."""
import subprocess,sys,os,re
H=os.path.dirname(os.path.abspath(__file__)); bad=0; n=[0,0]
for p in ('allowed.py','allowed2.py'):
    t=subprocess.run([sys.executable,'-B',os.path.join(H,p)],capture_output=True,text=True); k=0
    if t.returncode: print(p,'stopped',t.stderr[-300:]); bad+=1
    for l in t.stdout.split('\n'):
        m=re.search(r'edges.*?(\d+)\s+clash\s+(\d+)',l)
        if not m: continue
        k+=1
        if 'without (' in l: continue                                   # which of three edges is needed: information only
        c=('control' in l) or ('no roof' in l) or ('older line not cut' in l); n[c]+=1; ok=(int(m[2])>0)==c and int(m[1])>0; bad+=not ok
        if not ok: print('UNEXPECTED',p,l)
    if not k: print(p,'printed no list'); bad+=1
print('RESULT allowed edges: lists',n[0],'controls',n[1],'PASS' if not bad and n[0] and n[1] else 'FAIL')
