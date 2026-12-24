# Compares the logs with the numbers that the paper prints. usage: check_paper.py LOGDIR reference|new|quick|control
# "control" changes one expected number; the comparison must then fail (verify_all.sh tests this).
import os,re,sys
D,mode=sys.argv[1:3];HERE=os.path.dirname(os.path.abspath(__file__));bad=[];n=0
def log(x):
    q=os.path.join(D,x+'.log')
    if not os.path.exists(q): bad.append('missing log '+x);return ''
    return open(q,errors='replace').read()
def need(what,cond):
    global n;n+=1
    if not cond: bad.append(what)
def num(t,key):
    m=re.search(re.escape(key)+r'\s*(-?[0-9.]+(?:e[-+]?\d+)?)',t);return float(m.group(1)) if m else float('nan')
near=lambda x,y,tol:abs(x-y)<=tol
# Table 3 of the paper: row, program -> least order, least surplus; and the number c
H={'half':1.4312e-10,'quarter':1.9831e-10,'wide':9.0516e-11}
T={('interval','half'):(.00520,.00022),('interval','quarter'):(.00974,.00098),('interval','wide'):(.00537,.00029),
   ('c','half'):(.00519,.00019),('c','quarter'):(.00974,.00041),('c','wide'):(.00537,.00023),
   ('python','half'):(.00554,.00054),('python','quarter'):(.01013,.00079),('python','wide'):(.00566,.00052)}
SIZE={'half':(5,20),'quarter':(64,1025),'wide':(61,1361)}
if mode=='control': T['interval','half']=(.00530,.00022)
progs=('interval','c') if mode=='quick' or not os.path.exists(os.path.join(D,'python_half.log')) and mode=='control' else ('interval','c','python')
for (p,r),(o,s) in T.items():
    if p not in progs: continue
    t=log(p+'_'+r);need(p+' '+r+' passes','RESULT' in t and 'PASS' in t and 'REFUSED' not in t and re.search(r'fails 0\b',t))
    need(p+' '+r+' least order',near(num(t,'min order'),o,2.1e-5));need(p+' '+r+' least surplus',near(num(t,'min surplus'),s,2.1e-5))
    need(p+' '+r+' number c',near(num(t,'H0 ' if p=='interval' else 'H0 = '),H[r],1.1e-14))
    d,k=SIZE[r];need(p+' '+r+' rectangles',near(num(t,'rectangles'),k,0) and (near(num(t,'designs'),d,0) if p!='interval' else True))
    if p=='python': need('list of rectangles complete, '+r,'missing 0' in t and 'of %d'%k in t)
    if p=='interval': need('surplus of the text '+r,num(t,'min surplus')>={'half':1.9e-4,'quarter':4.1e-4,'wide':2.3e-4}[r])
C=['interval_%s_%s'%(r,z) for r in H for z in ('field','eta')]+['c_%s_%s'%(r,z) for r in H for z in ('field','eta')]+['interval_half_field126']+(['python_half_'+z for z in ('field','product','domination')] if 'python' in progs else [])
for x in C: t=log(x);need('control '+x+' is refused','REFUSED' in t and 'PASS' not in t)
t=log('interval_half_field126');need('threshold of that control',near(num(t,'H0 '),1.81e-10,1e-12))
for x in ('constants','formulas','tests_one'): t=log(x);need(x,t.strip().split('\n')[-1].startswith('all as expected') and 'PROBLEM' not in t)
t=log('formulas');need('formulas as printed, least order',near(num(t,'20 rectangles, least order'),.0052,2.1e-5));need('formulas as printed, least surplus',near(num(t,'(11.2) as printed, half, least surplus'),.00022,2.1e-5));need('formulas, controls',t.count('control: ')==4)
t=log('constants');need('star 8',near(num(t,'largest eigenvalue of sum(2T-t sg sg)'),8,1e-3));need('9216','9216 holds' in t);need('gap',near(num(t,'bound .65'),.67988,1e-3))
t=log('tests_two');need('tests_two',t.count('as expected')==4 and 'PROBLEM' not in t)
t=log('trial');need('trial energies','as expected' in t and 'PROBLEM' not in t);need('trial energy at mu=0','6g 1.5389094 nu 0.5000000' in t)
t=log('murange');need('cluster bound',near(num(t,'6G(1/4) <='),1.250966,2e-6));need('range of mu','[-4.71245, -1.51494]' in t)
t=log('checks');need('cover',t.count('not excluded pieces 0')==3);need('trial energies, second program',num(t,'largest stated minus own')<1e-6);need('translate',num(t,'averaged gain, rel. error')<1e-12 and num(t,'averaged cost, rel. error')<1e-12 and num(t,'K(U)-2E(0) min')>=0)
m=re.search(r'mu in \[(-[0-9.]+), (-[0-9.]+)\]',t);need('range of mu, second program',m and near(float(m.group(1)),-4.71245,1.1e-5) and near(float(m.group(2)),-1.51494,1.1e-5));need('density 1/10','[-5.9374, -3.8025]' in t);need('end of the proof',len(re.findall(r'lam\*Cf\+1/20 = 0\.4990',t))==3)
for r in H: need('text '+r,'as expected' in log('text_'+r))
# the same numbers must stand in the source of the paper
q=os.path.join(HERE,'..','explicit-critical-field.tex')
if os.path.exists(q):
    s=open(q).read()
    for x in ('1.431\\cdot10^{-10}','1.983\\cdot10^{-10}','9.051\\cdot10^{-11}','.00520','.00974','.00537','.00519','.00554','.01013','.00566','1.250966','-4.7125','-1.5149','[-5.94,-3.80]','9216','624'): need('paper prints '+x,x in s)
print('\n'.join('DIFFERS: '+b for b in bad));print(n,'comparisons,',len(bad),'differ');sys.exit(1 if bad else 0)
