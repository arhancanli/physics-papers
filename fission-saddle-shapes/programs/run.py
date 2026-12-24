# Runs the programs of the paper and compares the new logs with the stored ones.
# usage (in the main folder): python3 programs/run.py STAGE [JOBS] [OUTPUT_FOLDER]
#   logs       nothing is computed: the stored logs are read, the tables of the paper are compared with them
#   quick      cell 09 completely with both programs (13 nodes and the join), one of the six single values, the controls
#   cell NN    one cell completely, NN = 00 to 09        six        the six single values, both programs
#   controls   six runs on cell 09 that must be refused  full       everything
# JOBS: number of processes at the same time (each below 400 MB).  Every line "ok" is a finished run whose last line has the right verdict.
import sys,os,re,json,shutil,subprocess
from concurrent.futures import ThreadPoolExecutor
A=sys.argv[1:]; cell=A.pop(1) if A and A[0]=='cell' else None; STAGE=A[0] if A else 'quick'; JOBS=int(A[1]) if len(A)>1 else 1; OUT=os.path.abspath(A[2] if len(A)>2 else 'verify-out'); PY=os.environ.get('PYTHON') or sys.executable
ENV=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1'); os.makedirs(OUT,exist_ok=True); bad=[]
def stored(p): return open(os.path.join('logs',p)).read()
def numbers(s):   # numbers of a log without times, memory and the line about the making of the surface
    s=re.sub(r'(?m)^polish:.*$|\[\d+ s(, \d+ MB)?\]|memory \d+ MB',' ',s); return [float(v) for v in re.findall(r'(?<![\w.])[-+]?\d+\.?\d*(?:e[-+]?\d+)?(?![\w.])',s)]
def compare(name,new,old):
    a,b=numbers(new),numbers(old); d=[abs(x-y)/max(abs(x),abs(y)) for x,y in zip(a,b) if x!=y and max(abs(x),abs(y))>1e-15]; return 'identical numbers' if a==b else 'numbers: %d and %d, %d differ, largest relative difference %.0e'%(len(a),len(b),len(d),max(d or [0]))
def run(name,cmd,verdict,old=None):
    f=os.path.join(OUT,name.replace('/','_')+'.log')
    with open(f,'w') as h: subprocess.run([PY,'-B']+cmd,stdout=h,stderr=subprocess.STDOUT,env=ENV)
    s=open(f).read(); last=(s.strip().splitlines() or [''])[-1]; ok=re.search(verdict,last) is not None
    print('%s %s%s'%('ok  ' if ok else 'FAIL',name,'  ('+compare(name,s,old)+')' if ok and old else '' if ok else ': '+last[:150]),flush=True)
    if not ok: bad.append(name)
    return ok
def pool(jobs):
    with ThreadPoolExecutor(JOBS) as p: list(p.map(lambda j: run(*j),jobs))
def section(k,n): s=stored('interval/nodes_%s.log'%k); i=s.index('== %s\n'%n); j=s.find('\n== ',i+1); return s[i+len(n)+4:j if j>0 else None]
done=set()
def nodes(c):
    for k in ('one','two'): os.makedirs(os.path.join(OUT,k),exist_ok=True)
    new=[n for n in c['nodes'] if n not in done]; done.update(new)
    for n in new: shutil.copyfile('data/surfaces/%s.json'%n,os.path.join(OUT,'one',n+'.json'))
    pool([('node1/'+n,['programs/one/xnode.py','data/cells/spec/%s.json'%n,os.path.join(OUT,'one')],'^RESULT node %s .* OK'%re.escape(n),section('one',n)) for n in new]+[('node2/'+n,['programs/two/x2node.py','data/surfaces/%s.json'%n,os.path.join(OUT,'two',n+'.pkl')],'^RESULT node2 %s .* OK'%re.escape(n),section('two',n)) for n in new])
def joins(i): pool([('join1_'+i,['programs/one/xjoin.py','data/cells/cell_%s.json'%i,os.path.join(OUT,'one')],r'^RESULT cell %s .*\] OK GLUE'%i,stored('interval/join1_%s.log'%i)),('join2_'+i,['programs/two/x2join.py','data/cells/cell_%s.json'%i,os.path.join(OUT,'two')],r'^RESULT2 cell %s .*\] OK GLUE'%i,stored('interval/join2_%s.log'%i))])
def whole(i): nodes(json.load(open('data/cells/cell_%s.json'%i))); joins(i)
def glue(folder,tag):
    for p in '12': run('glue%s_%s'%(p,tag),['programs/check/glue.py']+[os.path.join(folder,'join%s_%02d.log'%(p,i)) for i in range(10)],'^RESULT glue: one curve over .* 10 cells OK$')
def six(xs):
    pool([j for x in xs for j in (('six1_x'+x,['programs/one/cert.py','data/six/shape_%s.json'%({'0.7':'0.7a'}.get(x,x))],'^RESULT x=%s OK'%x,stored('six/program1_x%s.log'%x)),('six2_x'+x,['programs/two/prog2.py','data/six/shape_%s.json'%({'0.7':'0.7a'}.get(x,x))]+{'0.75':[],'0.7':['1.4','100','600','0.08','150','42']}.get(x,['1.0','70']),'^RESULT2 x=%s OK'%x,stored('six/program2_x%s.log'%x)))])
def controls():   # cell 09; the nodes must be there already
    c=json.load(open('data/cells/cell_09.json')); K=20
    def add(v): m,e=int(v[0]),int(v[1]); f=min(e,-K); return [str((m<<(e-f))+(1<<(-K-f))),str(f)]
    W=os.path.join(OUT,'shifted'); os.makedirs(W,exist_ok=True)
    for n in c['nodes']: d=json.load(open('data/surfaces/%s.json'%n)); d['x']=add(d['x']); json.dump(d,open(os.path.join(W,n+'.json'),'w'))
    json.dump(dict(c,x0=add(c['x0'])),open(os.path.join(W,'cell.json'),'w')); run_all=[]
    for p,j,t in (('one','programs/one/xjoin.py',''),('two','programs/two/x2join.py','2')):
        for k in ('noS=1','half=1'): run_all.append(('must_fail_%s_%s'%(p,k[:-2]),[j,'data/cells/cell_09.json',os.path.join(OUT,p),k],r'^RESULT%s cell 09 .*\] FAIL GLUE'%t))
    pool(run_all+[('shifted/'+n,['programs/two/x2node.py',os.path.join(W,n+'.json'),os.path.join(W,n+'.pkl')],'^RESULT node2 .* OK') for n in c['nodes']])
    run('must_fail_two_shifted',['programs/two/x2join.py',os.path.join(W,'cell.json'),W],r'^RESULT2 cell 09 .*\] FAIL GLUE')
    for f,w in (('must_fail_one_noS','sign count False'),('must_fail_two_noS','sign count False'),('must_fail_one_half','contraction False'),('must_fail_two_half','contraction False'),('must_fail_two_shifted','contraction False')):
        if w not in open(os.path.join(OUT,f+'.log')).read(): bad.append(f+': refused for another reason'); print('FAIL',bad[-1])
def bump():   # cell 09: one coefficient of one surface changed by 2^-23
    c=json.load(open('data/cells/cell_09.json')); W=os.path.join(OUT,'bumped'); os.makedirs(W,exist_ok=True); n=c['nodes'][3]
    for o in c['nodes']: shutil.copyfile(os.path.join(OUT,'two',o+'.pkl'),os.path.join(W,o+'.pkl'))
    d=json.load(open('data/surfaces/%s.json'%n)); m,e=int(d['b'][4][0]),int(d['b'][4][1]); f=min(e,-23); d['b'][4]=[str((m<<(e-f))+(1<<(-23-f))),str(f)]; json.dump(d,open(os.path.join(W,n+'.json'),'w'))
    run('bumped/'+n,['programs/two/x2node.py',os.path.join(W,n+'.json'),os.path.join(W,n+'.pkl')],'^RESULT node2 .* OK'); run('must_fail_two_bumped',['programs/two/x2join.py','data/cells/cell_09.json',W],r'^AssertionError: no admissible ellipse|^RESULT2 cell 09 .*\] FAIL GLUE')
glue('logs/interval','stored'); run('tables',['programs/check/tables.py'],'^RESULT tables OK')
if STAGE=='quick': whole('09'); six(['0.95']); controls(); bump()
elif STAGE=='cell': whole(cell)
elif STAGE=='six': six(['0.95','0.9','0.85','0.8','0.75','0.7'])
elif STAGE=='controls': nodes(json.load(open('data/cells/cell_09.json'))); controls(); bump()
elif STAGE=='full': [whole('%02d'%i) for i in range(10)]; glue(OUT,'new'); six(['0.95','0.9','0.85','0.8','0.75','0.7']); controls(); bump()
elif STAGE!='logs': bad.append('unknown stage '+STAGE)
print('ALL RUNS PASSED (%s)'%STAGE if not bad else 'FAILED: '+'; '.join(bad)); sys.exit(bool(bad))
