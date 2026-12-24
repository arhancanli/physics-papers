#!/usr/bin/env python3
"""Compares the logs of the programs with the numbers printed in the paper. usage: check_paper.py LOGFOLDER [control]
With "control" one number is changed; the comparison must then fail."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1]; control = len(sys.argv)>2
tex = open(os.path.join(here,'..','three-dimensional-valence-bond-gap.tex')).read(); L = {f[:-4]:open(os.path.join(logs,f)).read() for f in os.listdir(logs) if f.endswith('.log')}
bad = []
def need(ok, what):
    if not ok: bad.append(what)
def num(name, pat): 
    m = re.search(pat,L[name]); need(m,(name,pat)); return float(m.group(1)) if m else float('nan')
# sums S_l: program A gives the value, program B an upper bound; the paper prints the upper bound
SP = {6:'0.9174',7:'0.3440',8:'0.1455',9:'0.0668'}; MP = {6:'55.82',7:'6.51',8:'4.09',9:'3.44'}; GP = {6:0.0014,7:0.10,8:0.20,9:0.20}; BP = {6:0.08,7:0.65,8:0.85,9:0.85}
if control: SP[7] = '0.3430'
for l in SP:
    a = num('angles_a',r'l=%d simple.*better of the two ([\d.]+)'%l); b = num('angles_b',r'l=%d S_l < ([\d.]+)'%l); s = float(SP[l])
    need(a<=s+1e-9 and b<=s+1e-9 and s-a<2e-4,('S',l,a,b,s)); need('$'+SP[l]+'$' in tex or '<'+SP[l] in tex,('S not printed',l))
    ma = num('rings_a',r'l=%d .*M_l = ([\d.]+)'%l); mb = num('rings_b',r'l=%d .*M_l < ([\d.]+)'%l); m = float(MP[l])
    need(ma<=m and mb<=m and m-ma<0.02,('M',l,ma,mb,m)); need('<'+MP[l] in tex,('M not printed',l))
    need(1-s>BP[l] and (1-s)/m>GP[l],('gap',l))
need(3.255<num('angles_a',r'l=5 simple.*better of the two ([\d.]+)')<3.265,'S_5')
# table of the 26 overlaps
rows = {(36,0):'5114',(12,0):'86',(12,3):'89',(4,1):'13',(4,3):'15'}; cells = {36:9,12:3,4:1}
got = {}
for m in re.finditer(r"vertices (\d+) kinds (\{.*?\}) strands (\d+) loops (\d+)",L['angles_b']):
    k = eval(m.group(2),{'__builtins__':{}}); key = (int(m.group(1)),k.get('M',0)); got.setdefault(key,set()).add((int(m.group(3))+int(m.group(4)),tuple(sorted((k.get('A',0),k.get('C',0)),reverse=True))))
for key,n in rows.items():
    need(len(got.get(key,()))==1,('row',key)); t,(a,c) = next(iter(got[key])); need(str(t)==n,('count',key,t))
    val = [re.search(r"RESULT l=%d .*?\(%d, %d\): '([\d.]+)'"%(l,*key),L['angles_b']).group(1) for l in (6,7,8)]
    need(re.search(r'\$%d\$ & \$\d\$ & \$%d\$ & \$%d\$ & \$%d\$ & \$%s\$ & \$%s\$ & \$%s\$ & \$%s\$'%(cells[key[0]],a,c,key[1],n,*map(re.escape,val)),tex),('table',key,val))
need(L['angles_b'].count('vertices ')>=13 and 'kind M in the 26 overlaps: 30' in L['angles_b'],'30 vertices')
# the list of rings
need('steps: 36 | rings used: 40 ' in L['rings_a'] and 'contains the box: True' in L['rings_a'],'list A'); need('steps 36 rings 40 | steps in which (H3) fails: 14' in L['rings_b'],'list B')
for w in ('list of $36$ sets','$40$ rings in all','happens in $14$ steps'): need(w in tex,w)
# facts about the net
for n in ('net_a','net_b'):
    need('{10: 10, 14: 14, 16: 112, 18: 282, 20: 600}' in L[n],('cycles',n)); need(re.search(r'K = (number.*: )?37',L[n]),('K',n)); need(re.search(r'in common: True',L[n]),('common',n))
    need(num(n,r'Psi\(b\)/b < ([\d.]+)')<=0.932 and 'Psi(b) < b: True' in L[n],('Psi',n)); need('False' not in L[n],('False in',n))
need('$10,14,112,282,600$' in tex and '$K=37$' in tex and '\\Psi<0.932' in tex,'net numbers in the paper'); need(num('net_a',r'2g < ([\d.]+)')<0.667,'2 xi')
need(L['net_a'].count('rank of the square rings = 3')==4 and 'vertices 108 chains 189' in L['net_a'] and 'vertices 108 chains 189' in L['net_b'],'box and tori')
need('RESULT all tests passed: True' in L['small_tests'],'small tests')
for l,v in ((6,('0.015625','0.035321')),(7,('0.007814','0.014020'))): need(re.search(r'l=%d tree 2: .*exact angle %s, bound %s'%(l,*map(re.escape,v)),L['small_tests']),('tree',l))
print('MISMATCH: '+'; '.join(map(str,bad)) if bad else 'the logs agree with the paper'); sys.exit(1 if bad else 0)
