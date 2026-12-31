# Measured curves (curves.csv): tests Q and chord; single ratios (table in the paper).
import numpy as np
from curve import h
from data_core import D
def tests(p,s=0.):        # s: relative error of T_c
    t=np.array([a for a,b in p])/(1+s); y=np.array([b for a,b in p]); Q=y/(t*t*-np.log(t)); n=range(len(t)); H=[h(x) for x in t]
    ch=lambda a,b:min([(y[i]/y[j]*H[j]/H[i],t[i],t[j]) for i in n for j in n if t[i]<.6 and a<t[j]<b],default=(9,0,0))
    return min((Q[i]/Q[j],t[i],t[j]) for i in n for j in n if t[i]<t[j]-.05 and t[j]<.93),ch(.65,.82),ch(.82,.93)
print('smallest Q(T)/Q(T1) | smallest chord ratio with T1 in .65-.82 | the same with T1 in .82-.93; in brackets: T_c moved by -1 and +1 per cent')
for n,p in D.items():
    if len(p)<6: continue
    p.sort(); a=[tests(p,s) for s in (0,-.01,.01)]; print('%-28s %2d | '%(n,len(p))+' | '.join('%.2f (%.2f-%.2f) at %.2f, %.2f'%(a[0][q][0],a[1][q][0],a[2][q][0],*a[0][q][1:]) for q in range(3)))
# error of reading: the field axis of the figures shifted by 0.3 point (Nb .002 of its unit, NbSe2 and MgB2 .033 T, KFe2As2 .013 T)
for n,p in D.items():
    if len(p)<8: continue
    e=.002 if n[:3]=='Nb,' else .013 if n[0]=='K' else .033; a=[tests([(t,y+x*e) for t,y in p]) for x in (-1,1)]; print('axis shifted, %-28s '%n+' | '.join('%.2f-%.2f'%tuple(sorted(b[q][0] for b in a)) for q in range(3)))
p=np.array(sorted(D['MgB2, along c'])); p=p[(p[:,0]>.7)&(p[:,0]<.93)]; c=np.polyfit(p[:,0],p[:,1],1); print('MgB2 along c: the line through the points between .7 and .93 T_c reaches zero field at %.3f T_c'%(-c[1]/c[0]))
for n in ('MgB2, along c','KFe2As2, in the plane'): print('T_c raised by 0 1 2 3 4 5 per cent, chord ratio with T1 in .65-.82, %-22s '%n+' '.join('%.3f'%tests(D[n],x/100)[1][0] for x in range(6)))
print('single ratios c = H_c2(0)/(T_c |slope|), numbers as printed in the sources')
for n,B,s,T in (('UTe2 a',12,15,2.1),('UTe2 b',23,23,2.1),('UTe2 c',17,6,2.1),('CeCoIn5 in the plane',11.6,30.5,2.241),('CeCoIn5 along c',4.95,10.8,2.241),('KFe2As2 in the plane',4.47,3.8,2.79),('KFe2As2 along c',1.25,.71,2.79),('LiFeAs in the plane',30,39.6/.69,1)): print('%-22s %.3f'%(n,B/s/T))
print('single ratios R = E_c(0)/(T_c dC) = [U/(dC/T_c)]/T_c^2, columns of Table I of arXiv 1512.06144 (Pb, Hg: U there, jump from arXiv 1105.4289)')
T1=dict(UPt3=(.05455,.54),CeCu2Si2=(.06174,.65),CeCoIn5=(.6991,2.28),PuCoGa5=(40.0,18.5),Al=(.242,1.175),Sn=(2.159,3.71),Ta=(2.95,4.48),V=(3.719,5.11),Nb=(11.35,9.17),Nb3Sn=(34.47,17.8),MgB2=(217.1,38.7),LiFeAs=(33.84,14.8),FeSe=(8.511,8.11),Pb=(46.8/8.14,7.196),Hg=(9.82/4.56,4.15))
print(' '.join('%s %.3f'%(n,a/b**2) for n,(a,b) in T1.items()))
