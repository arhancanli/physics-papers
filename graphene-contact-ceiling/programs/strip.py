# Lattice strips against the limit formulas: random contacts, both directions
from common import *
rng=np.random.default_rng(1); big=[]
print('ACROSS the zigzag lines, contacts with the period of the lattice; lengths 480 and 960 rows, error 1/M removed')
e=[];F=[];p=[];Fp=[];T=[];X=[]
for kind,r in (('tr',1),('mag',1),('tr',2),('mag',2)):
    for b in range(5):
        WL,WR=contact(rng,25,kind,r),contact(rng,25,kind,r); s,f=longstrip(480,WL,WR,r,'across'); xL,xR=phases(WL,r,True),phases(WR,r,False); a,c=law(xL,xR); X+=list(abs(np.concatenate([xL,xR])).max(0)); e+=list(s);F+=list(f);p+=list(a);Fp+=list(c);T+=[kind]*25; mem()
e,F,p,Fp=map(np.array,(e,F,p,Fp)); ok=np.array(X)<1.55
for i in range(0,500,2): print('POINT %s %.4f %.4f'%(T[i],e[i],F[i]))
test('500 random contacts: lattice and limit formula agree',ok.sum()>480 and abs(e-p)[ok].max()<4e-3 and abs(F-Fp)[ok].max()<8e-3,'%d with all phases below 1.55: largest difference sigma %.1e F %.1e; the others (nearly closed in one valley, slow in 1/M): %.1e'%(ok.sum(),abs(e-p)[ok].max(),abs(F-Fp)[ok].max(),abs(e-p)[~ok].max() if (~ok).any() else 0))
test('sigma <= 4/pi',(e<LIM+1e-4).all(),'largest %.5f of 4/pi = %.5f'%(e.max(),LIM))
test('1/3 <= F <= 1-(pi/6) sigma',((F>1/3-2e-4)&(F<1-PI/6*e+2e-4)).all(),'smallest F %.4f, smallest distance to the upper line %.1e'%(F.min(),(1-PI/6*e-F).min()))
x0=law(np.zeros((2,1)),np.zeros((2,1)))[0]; control('the formula without the contact phases',abs(p-x0).max()<4e-3)
one=fixed([[-1j,0],[0,-1j]])
print('one contact -i on all end atoms, 60, 120, 240, 480, 960 rows:',*['%.4f'%lattice(M,one,one,1,'across')[0][0] for M in (60,120,240,480,960)])
print('ALONG the zigzag lines, the three classes of length')
e=[];F=[];p=[];Fp=[];w=[];K=[]
for kind,r in (('tr',1),('mag',1),('tr',2),('mag',2)):
    for b in range(3):
        WL,WR=contact(rng,15,kind,r),contact(rng,15,kind,r)
        for M in (480,481,482):
            a=(WL,WR,r,'along'); s1,f1=lattice(M,*a); s2,f2=lattice(2*M-M%3,*a); s,f=2*s2-s1,2*f2-f1; l,fl=alonglaw(WL,WR,r,M); e+=list(s);F+=list(f);p+=list(l);Fp+=list(fl);w+=list(alonglaw(WL,WR,r,M+1)[0]); K+=[kind]*15; mem()
e,F,p,Fp,w=map(np.array,(e,F,p,Fp,w)); ok=p>.02
for i in range(0,540,3): print('POINT along-%s %.4f %.4f'%(K[i],e[i],F[i]))
test('180 random contacts, 3 classes: lattice and limit formula agree',abs(e-p).max()<1e-2 and abs(F-Fp)[ok].max()<2e-2,'largest difference sigma %.1e F %.1e'%(abs(e-p).max(),abs(F-Fp)[ok].max()))
test('sigma <= 1.0738287 x 4/pi',(e<KAPPA*LIM).all(),'largest %.5f x 4/pi; smallest F %.4f'%(e.max()/LIM,F.min()))
control('the formula of the wrong class of length',abs(e-w).max()<1e-2)
v=[alonglaw(one,one,1,M)[0][0] for M in (960,961,962)]; test('contact -i on all end atoms: three limits',abs(np.array(v)-[1.1547,.9968,.9968]).max()<2e-4,'%.4f %.4f %.4f'%tuple(v))
b=.73205;g=2.5031; s,f=lattice(2400,fixed([[-1j*g,b-1],[b-1,0]]),fixed([[0,b-1],[b-1,-1j*g]]),1,'along'); test('a contact near the ceiling, 2400 columns',s[0]/LIM>1.0732 and s[0]<KAPPA*LIM,'%.5f x 4/pi, F %.4f'%(s[0]/LIM,f[0]))
control('sigma <= 4/pi along the zigzag lines',s[0]<=LIM); control('F >= 1/3 along the zigzag lines',f[0]>=1/3)
finish()
