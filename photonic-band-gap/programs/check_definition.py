# compares the definition printed in the paper with the coefficient files, star by star, in exact integers; also the closed formula of crystal A
import os,itertools,cmath,math
H=os.path.dirname(os.path.abspath(__file__))
G0=[(0,0,0),(1,1,1),(2,2,0),(3,1,1),(2,2,2),(4,0,0),(3,3,1),(4,2,2),(3,3,3),(5,1,1)]
n={'A':(4220,968,-105,-57,152),'B':(5890,1150,137,-117,-126,-37,119,10,-91,-38),'C':(6275,1057,95,-94,-87,-57,93,16,-84,-39)}
T=[(p,s) for p in itertools.permutations(range(3)) for s in itertools.product((1,-1),repeat=3) if s[0]*s[1]*s[2]==1]
def star(g0):
    d={}
    for p,s in T:
        g=tuple(s[i]*g0[p[i]] for i in range(3)); q,r=divmod(sum(g0)-sum(g),4); assert r==0
        for h in (g,tuple(-x for x in g)):
            v=-1 if q%2 else 1; assert d.setdefault(h,v)==v,('the two rules contradict each other',g0,h)
    return d
ok=len(T)==24
for nm,c in n.items():
    f={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(H+'/coefficients/%s.txt'%nm) if l[0]!='#'}; tot=0
    for g0,m in zip(G0,c):
        d=star(g0); good=all(f.get(g)==m*v for g,v in d.items()); ok&=good; tot+=len(d); print(nm,g0,'vectors',len(d),'agrees' if good else 'DIFFERS')
    ok&=tot==len(f)
C,Sn=math.cos,math.sin
def closed(x,y,z):
    return (4220+3872*C(x+y+z)-7744*C(x)*C(y)*C(z)+420*(Sn(2*x)*Sn(2*y)+Sn(2*y)*Sn(2*z)+Sn(2*z)*Sn(2*x))+1216*C(2*x)*C(2*y)*C(2*z)
      -228*(C(3*x)*C(y-z)+C(3*y)*C(z-x)+C(3*z)*C(x-y))+228*(Sn(3*x)*Sn(y+z)+Sn(3*y)*Sn(z+x)+Sn(3*z)*Sn(x+y)))
f={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(H+'/coefficients/A.txt') if l[0]!='#'}
# both sides are trigonometric polynomials of degree at most 3 in each variable, so equality on a grid of 8 x 8 x 8 points is equality
e=max(abs(closed(*X)-sum(c*C(sum(a*b for a,b in zip(g,X))) for g,c in f.items())) for X in itertools.product([2*math.pi*j/8 for j in range(8)],repeat=3))
ok&=e<1e-8; print('closed formula of A against the file, largest difference on the grid %.1e'%e); print('DEFINITION AGREES' if ok else 'DEFINITION DOES NOT AGREE')
