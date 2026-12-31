# Infinitely long strips, contacts with a period of 1, 2, 3, 6 and 12 cells in both directions: random contacts and gradient ascent over all entries.
from exact import *
test('eliminated strip and whole strip',max(whole(N,d,dirac(N,d)[0],n,contacts(N,d,'MP')[0],u) for d in 'ab' for N in (1,2,3,6) for n in (4,7) for u in (.31,-1.2))<1e-10)
E=np.diag([1,0]),np.diag([0,1]); s=sigma(1,'a',[[-1j*x for x in E]]*2,1,True); test('absorbers -i on the end atoms: 4/pi and 1/3',abs(s[0]-1)<1e-5 and abs(s[1]-1/3)<1e-5)
x=contacts(1,'a','NP'),contacts(3,'a','TR'),contacts(1,'b','TR'),contacts(2,'b','MP'); test('formula for infinite length and 10^7 rows',max(abs(sigma(N,d,w,1,True)[0]-sigma(N,d,w,10**7+q,False)[0]) for (N,d,q),w in zip(((1,'a',3),(3,'a',3),(1,'b',0),(2,'b',0)),x))<1e-4)
R=[]
for d in 'ab':
    for N in (1,2,3,6):
        for cl in ('TR','NP','MP'):
            r=np.array([sigma(N,d,contacts(N,d,cl),i%6+1,True) for i in range({1:120,2:80,3:80,6:40}[N])]); apart=d=='a' and N<3; R+=[(apart,*x) for x in r]
            test('%s period %d %s, %d random contacts'%(d,N,cl,len(r)),r[:,0].max()<(1+1e-5 if apart else KAPPA) and (not apart or (r[:,1].min()>1/3-1e-5 and (r[:,1]+2/3*r[:,0]).max()<1+1e-5)),'largest sigma %.4f x 4/pi, smallest F %.4f'%(r[:,0].max(),r[:,1].min()))
R=np.array(R); low=R[(R[:,0]==0)&(R[:,2]<1/3-1e-5)]; print('contacts that can mix the valleys: %d, with F below 1/3: %d, of these with sigma below 4/pi: %d'%((R[:,0]==0).sum(),len(low),(low[:,1]<1).sum()))
top=0; sl=0
for N,d,cl,ns,it,dg in ((1,'b','TR',12,400,0),(1,'b','NP',8,400,0),(1,'b','MP',40,500,0),(2,'b','TR',4,200,0),(2,'b','MP',4,200,0),(2,'a','MP',4,200,0),(3,'a','TR',8,300,0),(3,'a','NP',4,300,0),(3,'a','MP',12,300,0),(6,'a','TR',3,200,0),(6,'a','MP',2,150,0),(12,'a','TR',1,60,1)):
    r=[climb(N,d,cl,i%6+1,it,dg,True) for i in range(ns)]; b=max(x[0] for x in r); sl=max(sl,max(x[1] for x in r)); f=2 if d=='a' and N==2 else 1; top=max(top,b*f)
    test('%s period %d %s, %d ascents%s'%(d,N,cl,ns,', a potential and an absorber on each atom' if dg else ''),b*f<(1+1e-5 if f==2 else KAPPA+1e-6),'largest sigma %.6f x 4/pi'%(b*f))
test('gradient against differences',sl<1e-4)
control('sigma <= 4/pi for every period',top<=1); control('a ceiling lower by one part in a thousand',top<=KAPPA*.999); control('F >= 1/3 for every period',len(low)==0)
finish()
