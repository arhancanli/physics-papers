# Compares the outputs of metal_a.py and metal_b.py with each other and with the theorem. usage: compare.py metal_a.log metal_b.log
import re, sys, math
bad=0
def test(name,ok,info=''):
    global bad; print(('ok    ' if ok else 'FAIL  ')+name+' '+info); bad+=(not ok)
def control(name,holds,info=''):
    global bad; print('CONTROL '+name+(': ACCEPTED ' if holds else ': refused ')+info); bad+=bool(holds)
num=r'[-+]?[0-9.]+(?:e[-+]?[0-9]+)?'
def read(p,key):
    d={}
    for l in open(p):
        if l.startswith(key+' '): v=[float(x) for x in re.findall(num,re.sub(r'Gamma\(0,2T,6T\)/T|rho/T|m2','',l))]; d[v[0],v[1]]=v[2:]      # rho/T, limit, G0 G2 G6, limits, slope, m2
    return d
a,b,one=read(sys.argv[1],'DATA'),read(sys.argv[2],'DATA'),read(sys.argv[1],'ONELEVEL'); common=sorted(set(a)&set(b)); Ts=sorted({t for t,_ in a})
test('20 points of A, 4 common points',len(a)==20 and len(common)==4 and len(one)==2)
test('A and B agree',max(abs(a[k][i]/b[k][i]-1) for k in common for i in (0,2,3,4))<1e-3,'largest relative difference %.1e'%max(abs(a[k][i]/b[k][i]-1) for k in common for i in (0,2,3,4)))
near=lambda c: all(abs(a[Ts[0],j][0]/(c*a[Ts[0],j][1])-1)<2e-3 for j in (.3,.6))
test('rho/T at T = .001 against the limit',near(1.),' '.join('%.5f'%(a[Ts[0],j][0]/a[Ts[0],j][1]) for j in (.3,.6)))
control('the limit multiplied by 1.01',near(1.01))
dist=lambda j:[1-a[t,j][0]/a[t,j][1] for t in Ts]; test('distance to the limit decreases with T',all(x<y for j in (.3,.6) for x,y in zip(dist(j),dist(j)[1:])),' '.join('%.4f'%x for x in dist(.6)))
g=max(abs(a[Ts[0],j][2+i]/a[Ts[0],j][5+i]-1) for j in (.3,.6) for i in range(3)); test('Gamma(xT)/T at T = .001, x = 0, 2, 6, against kappa x coth(x/2)',g<4e-3,'largest relative difference %.1e'%g)
for j in (.3,.6):
    s=(a[.001,j][8]-a[.003,j][8])/math.log(3); k=a[.001,j][5]/math.pi; test('slope of -Re Sigma_c grows by 2 kappa/pi per unit of log(1/T), Jc = %g'%j,abs(s/k-1)<.02,'%.4f, %.4f'%(s,k))
m=max(v[9] for v in a.values()); test('||m||^2 J^2/T below 16/pi^2',m<16/math.pi**2,'largest %.4f, bound %.4f'%(m,16/math.pi**2))
o=[one[t,.6][0] for t in (.1,.01)]; test('one level only: rho/T falls',o[1]<.2*o[0],'%.4f %.4f'%tuple(o)); control('one level only: rho/T has the same limit',abs(o[1]/one[.01,.6][1]-1)<.1)
print('RESULT ok' if not bad else 'RESULT FAILED %d'%bad)
