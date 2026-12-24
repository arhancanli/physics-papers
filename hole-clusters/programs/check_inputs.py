# Compares inputs/ with the folders two-holes-binding and hole-pairs-attract of the same collection.   usage: check_inputs.py DIRECTORY-THAT-CONTAINS-THEM
# If a folder is not there, only the form of the file is checked and this is said.
import sys,os,re,glob
here=os.path.join(os.path.dirname(os.path.abspath(__file__)),'inputs');up=sys.argv[1];rows=lambda f:[l.split() for l in open(os.path.join(here,f)) if l[0]!='#'];bad=0
def say(name,ok):
    global bad
    bad+=not ok;print('equal   ' if ok else 'DIFFERS ',name)
a=rows('one_hole.txt');b=rows('two_holes.txt');c=rows('four_hole_sums.txt');say('form: 15 bounds for one hole, 19 for two holes, 10 states with four holes',(len(a),len(b),len(c))==(15,19,10))
f=os.path.join(up,'two-holes-binding','programs','grid.txt')
if os.path.exists(f):say('one hole: grid.txt of two-holes-binding',[z.split(':') for z in open(f).read().split()]==a)
else:print('not found: two-holes-binding')
g=sorted(glob.glob(os.path.join(up,'hole-pairs-attract','programs','logs','a_*.log')))
if g:
    d={}
    for q in g:
        for l in open(q):
            m=re.search(r'J (\d+)/1000 g (-?\d+) eta (-?\d+)/10000: E2-E0 >= \S+ .* PROVED',l)
            if m and 'NOT PROVED' not in l:j,h,e=map(int,m.groups());d[j,h]=20*j*(1+h)+e
    say('two holes: %d logs of hole-pairs-attract'%len(g),d=={(int(x),int(y)):int(z) for x,y,z in b})
else:print('not found: hole-pairs-attract')
f=os.path.join(up,'hole-pairs-attract','programs','logs','sums.txt')
if os.path.exists(f):say('four holes: sums.txt of hole-pairs-attract',[re.sub(r'^CHECK (\S+) .*? N ',r'SUMS \1 N ',l).split() for l in open(f) if ' four_' in l]==c)
print('RESULT',bad==0);sys.exit(0 if bad==0 else 2)
