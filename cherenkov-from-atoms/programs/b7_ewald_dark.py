# dark cases v = .98/n with more nodes on the contour: the value has to go to 0
import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import ewald; ewald.guard(); ewald.limit(); from ewald import *
for nt in (48,120,240):
    print('nodes',nt,'largest |D| over 3 paths:',*(f'n={n} w={w}: {max(abs(D(n,w,.98/n,b,.2,8,nt)) for b in ((.5,.5),(.3,.1),(.05,.02))):.0e};' for n in (1.33,1.5) for w in (.4,.2,.1,.05,.025)))
print('MB',rss())
