# Reads the logs in the folder given and tests every number that the paper uses.
import re, sys
L=lambda n:open(sys.argv[1]+'/'+n+'.log').read(); num=lambda s:[float(x) for x in re.findall(r'-?\d*\.\d+(?:e-?\d+)?|-?\d+',s)]; bad=0
def ok(n,c):
    global bad; bad+=not c; print(('ok   ' if c else 'FAIL ')+n)
near=lambda a,b,e: len(a)==len(b) and all(abs(x-y)<=e for x,y in zip(a,b))
line=lambda s,k:[l for l in s.splitlines() if l.startswith(k)][0]
c=L('curve'); m=L('models'); r=L('ratio'); s=L('strong'); e=L('eliashberg'); e2=L('eliashberg2'); d=L('data')
ok('curve h',near(num(line(c,'h  ')),[.5905,.5888,.5835,.5628,.5287,.4821,.4240,.3554,.2774,.1912,.0982,.0496],1e-4)); ok('curve k',near(num(line(c,'k  ')),[.1658,.1676,.1735,.1988,.2273,.2462,.2507,.2385,.2082,.1588,.0896,.0474],1e-4))
ok('two formulas',num(line(c,'largest difference').split(':')[1])[0]<1e-10); ok('chord line',near(num(line(c,'chord t1=0.90').split('.90',1)[1]),[.6016,.5998,.5945,.5733,.5386,.4912,.4320,.3621,.2826,.1948],1e-4)); ok('log-concavity',num(line(c,'largest second').split(':')[1])[0]<1e-9)
ok('repulsion',near(num(line(c,'lam=0.20')[8:])[:6],[.5905,.5382,.5087,.4587,.4223,.3996],2e-4) and near(num(line(c,'lam=0.25')[8:])[:6],[.5904,.5361,.5036,.4452,.3995,.3692],2e-4))
for k in ('floor curve h','weaker curve k','chord test'): ok('models: '+k,'violations 0,' in line(m,k))
ok('models: H_c2/(T^2 ln)',' 0 of 120 ' in line(m,'H_c2/(T^2')); ok('cylinder reaches the floor',abs(num(line(m,'cylinder at').split('floor')[1])[0]-1)<1e-4); ok('spin',near(num(line(m,'cylinder with').split('t=.3:')[1]),[.529,.504,.448,.333,.138],2e-3))
ok('ratio: random models',num(line(r,'400').split('R/R0')[1])[0]>1-1e-5); ok('constant density of states',abs(num(line(r,'constant').split('states')[1])[0]-.16578)<2e-4)
S=[num(l.split('.6:')[1]) for l in s.splitlines() if l.startswith('lam')]; ok('strong coupling, H_c2',near([x[0] for x in S],[.5831,.5803,.5854,.6256,.6756,.7622],1.5e-3))
E=lambda k,s:float(re.search(r'R=(\S+)',line(s,k)).group(1)); ok('strong coupling, R',near([E('one phonon lam=%g mu=0 '%x,e) for x in (.4,.6,1,1.5,2,3,6,10)],[.160,.144,.113,.101,.101,.108,.136,.165],1.5e-3))
ok('strong coupling, second program',abs(E('one phonon lam=1 mu=0 ',e)-E('lam=1 mu=0 ',e2))<5e-4 and abs(E('one phonon lam=2 mu=0 ',e)-E('lam=2 mu=0 ',e2))<5e-4 and abs(E('one phonon lam=1 mu=.1',e)-E('lam=1 mu=.1',e2))<5e-4 and abs(E('two phonons',e)-E('lead',e2))<5e-4)
ok('data: KFe2As2 in the plane is below, both windows',all(float(x.split('-')[1].split(')')[0])<.95 for x in line(d,'KFe2As2, in the plane').split('|')[2:])); ok('two components, search',min(float(x.split(' ')[0]) for x in line(m,'two components, search').split('->')[1:])>1)
q=L('channels'); w=L('chord_search')
ok('two bands: chord slopes',near([num(l[9:])[1] for l in q.splitlines() if l.startswith('d=')],[1.034,1.072,1.744,3.982],2e-3)); ok('two bands: chord test',num(line(q,'chord test').split('ratio')[1])[0]>1-1e-5)
ok('heat ratio with repulsion','3000 of 3000' in q and num(line(q,'heat ratio').split('R/R0')[1])[0]>1-1e-6); W=[num(l.split('levels:')[1]) for l in w.splitlines() if 'levels:' in l]; ok('chord statement, search',len(W)==4 and min(min(x[:2]) for x in W)>1)
ok('data: error of reading',len([l for l in d.splitlines() if l.startswith('axis shifted')])==7 and num(line(d,'axis shifted, KFe2As2, in the plane').split('|')[1])[-1]<.85)
for l in (m+r).splitlines():
    if l.startswith('CONTROL'): print(l); bad+='ACCEPTED' in l
print('RESULT '+('ok' if bad==0 else '%d failed'%bad))
