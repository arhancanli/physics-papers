# All numbers of the data section. Input: readings/h3s_readings.json (values read from the published figures). Units: 1e-10 A m^2, K, mT.
import json,os,numpy as np
d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','readings','h3s_readings.json')))
g=lambda k:np.array(d[k],float); fc,zf=g('in_field_FC_4mT'),g('in_field_ZFC_4mT'); tr={m:dict(d['trapped_after_FC_%dmT'%m]) for m in (2,5,10,15)}
f=lambda a,t:float(np.interp(t,a[:,0],a[:,1])); T0=172.5; x0=f(fc,T0)
gain={'against the level at 200 K':x0-np.mean([f(fc,197.5),f(fc,202.5)])}
for lo,hi,k in ((200,300,1),(200,250,1),(215,300,1),(250,300,1),(200,300,2)):
    q=(fc[:,0]>lo)&(fc[:,0]<hi); c=np.polyfit(fc[q,0],fc[q,1],k); gain['polynomial of degree %d, %d to %d K'%(k,lo,hi)]=x0-np.polyval(c,T0)
print('moment gained in the field at 172.5 K, 4 mT:'); [print('  %-36s %+.2f'%(k,v)) for k,v in gain.items()]
z=dict(map(tuple,d['in_field_ZFC_4mT'])); diff={t:round(v-z[t],2) for t,v in d['in_field_FC_4mT'] if t>=197 and t in z}
print('FC minus ZFC above the transition:',diff); big=max(diff.values()); top=max(gain.values())
# the same field-cooled value against the background taken from the zero-field-cooled curve, and the ceiling: largest value of all continuations plus two standard errors
zg={'level, 197 to 210 K':(x0-np.mean(zf[(zf[:,0]>=197)&(zf[:,0]<=210),1]),0.)}
for lo,hi,k in ((200,300,1),(200,240,1),(200,300,2)):
    q=(zf[:,0]>lo)&(zf[:,0]<hi); c,C=np.polyfit(zf[q,0]-T0,zf[q,1],k,cov=True); zg['polynomial of degree %d, %d to %d K'%(k,lo,hi)]=(x0-c[-1],C[-1,-1]**.5)
zg['parabola through the symbols (third reading)']=(d['third_reading']['gain_172.5K_against_parabola_through_ZFC_symbols_200_298K'],zg['polynomial of degree 2, 200 to 300 K'][1])
print('the same against the zero-field-cooled curve continued from above the transition (standard error of the continuation):'); [print('  %-36s %+.2f (%.2f)'%(k,*v)) for k,v in zg.items()]
q=(fc[:,0]>200)&(fc[:,0]<300); sc=np.std(fc[q,1]-np.polyval(np.polyfit(fc[q,0],fc[q,1],2),fc[q,0]),ddof=3)
ceil=max(v+2*np.hypot(e,sc) for v,e in zg.values()); print('ceiling: largest value plus two standard errors (continuation, and scatter %.2f of the field-cooled value): %.2f'%(sc,ceil))
for nm,c in (('field-cooled',fc),('zero-field-cooled',zf)):
    q=c[c[:,0]>=197]; dd=[q[i,1]-q[i+j,1] for j in (4,5,6) for i in range(len(q)-j)]; print('change of the %s curve on cooling by 20 to 30 K, anywhere above 197 K: %+.2f to %+.2f'%(nm,min(dd),max(dd)))
for name,t in (('program',tr),('eye',{m:dict(v) for m,v in ((2,[[172.5,d['eye']['trapped_2mT']]]),(5,[[172.5,d['eye']['trapped_5mT']]]))})):
    a,b=t[2][T0],t[5][T0]; m=a+(b-a)*2/3; print('trapped at 172.5 K, reading by %-7s: 2 mT %.2f, 5 mT %.2f, chord at 4 mT %.2f ; largest gain %.2f, ceiling %.2f ; ratios %.1f and %.1f ; 2 mT value alone against the ceiling %.2f'%(name,a,b,m,top,ceil,m/top,m/ceil,a/ceil))
t3=d['third_reading']; lo=(t3['trapped_2mT']+(t3['trapped_10mT']-t3['trapped_2mT'])/4); print('third reading: trapped 2 mT %.2f, 5 mT %.2f, 10 mT %.2f ; chord 2 to 5 mT at 4 mT %.2f, chord 2 to 10 mT %.2f, the latter less 15 per cent %.2f ; over the ceiling %.1f'%(t3['trapped_2mT'],t3['trapped_5mT'],t3['trapped_10mT'],t3['trapped_2mT']+(t3['trapped_5mT']-t3['trapped_2mT'])*2/3,lo,.85*lo,.85*lo/ceil))
m=3.1; print('trapped over ceiling %.2f ; a Curie moment of %.1f at 195 K rises by %.1f from 300 to 195 K'%(m/ceil,m,m*(1-195/300)))
print('steel piece 140 x 100 x 25 micrometres, saturated at 1.7e6 A/m: %.0e A m2'%(140e-6*100e-6*25e-6*1.7e6))
print('error of the in-field curve that would be needed: %.1f above the largest gain, %.1f above the ceiling'%(m-top,m-ceil))
print('background of the whole cell in the field: %.1f at 200 K, change from 300 to 200 K %+.1f ; per tesla %.1e A m2 from this curve, -4.06e-07 in the 2026 correction (100 K)'%(f(fc,200),f(fc,200)-f(fc,297.5),f(fc,200)*1e-10/4e-3))
q=(fc[:,0]>200)&(fc[:,0]<300); c=np.polyfit(fc[q,0],fc[q,1],2); print('scatter of the 5 K averages of the in-field curve about a parabola, 200 to 300 K: %.2f'%np.std(fc[q,1]-np.polyval(c,fc[q,0]),ddof=3))
print('FC minus ZFC in the field at 172.5 K: %.1f, less the differences above the transition (.4 to .8): %.1f to %.1f ; trapped %.1f'%(x0-f(zf,T0),x0-f(zf,T0)-.8,x0-f(zf,T0)-.4,m))
print('trapped per mT at 172.5 K:',{k:round(v[T0]/k,2) for k,v in tr.items()})
Vs=np.pi*(42.5e-6)**2*2.8e-6; print('if the trapped moment sat in the H3S disc: %.1e A/m, demagnetising field up to %.0f mT ; stored energy that lifts Theorem 2 at 4 mT: %.0e J'%(m*1e-10/Vs,m*1e-10/Vs*4e-7*np.pi*1e3,(m-ceil)*1e-10*4e-3))
# relation ZFC(H) = 2 FC(H/2) - FC(H) at 30 K
F=np.array([[0,0]]+d['trapped_after_FC_at_30K_share_of_saturation'],float)
print('30 K: field, measured ZFC, 2FC(H/2)-FC(H):',' | '.join('%g: %.2f %.2f'%(h,z,2*f(F,h/2)-f(F,h)) for h,z in d['trapped_after_ZFC_at_30K_share_of_saturation']))
# Proposition 1: a magnet of independent units with the two published 30 K curves
U=lambda k:np.array([[0,0]]+[[h,v] for h,v in d[k]]+[[2e4,1]],float); Fc,Zc=U('trapped_after_FC_at_30K_share_of_saturation'),U('trapped_after_ZFC_at_30K_share_of_saturation')
for X in (Fc,Zc): X[:,1]=np.minimum(np.maximum.accumulate(X[:,1]),1)+1e-9*np.arange(len(X))
q=(np.arange(20000)+.5)/20000; cq,sq=np.interp(q,Fc[:,1],Fc[:,0]),np.interp(q,Zc[:,1],Zc[:,0]); wq=np.maximum(sq-cq,cq); cen=np.r_[cq,-cq]; wid=np.r_[wq,wq]
def sweep(st,hs):
    for h in hs: st=np.where(h>=cen+wid,1,np.where(h<cen-wid,-1,st))
    return st
e1=e2=e3=0
for h,v in Fc[1:-1]: u=sweep(np.where(h>cen,1,-1),[h]); t=sweep(u,[h*k/20 for k in range(19,-1,-1)]); e1=max(e1,abs(t.mean()-v)); e3=max(e3,abs(u.mean()-t.mean()))
for h,v in Zc[1:-1]: e2=max(e2,abs(sweep(np.where(cen<0,1,-1),[h*k/20 for k in list(range(21))+list(range(19,-1,-1))]).mean()-v))
print('Proposition 1, 30 K, field: ZFC(H) against FC(H/2):',' | '.join('%g: %.2f %.2f'%(h,v,f(Fc,h/2)) for h,v in Zc[1:-1]),'; smallest s-2c %.1f mT, units where it is negative: %.1f per cent'%((sq-2*cq).min(),100*(sq<2*cq).mean()))
print('magnet of 40000 independent units: largest deviation from the published FC curve %.3f, from the ZFC curve %.3f of saturation; in-field minus trapped moment %.3f'%(e1,e2,e3))
# precision needed for the ramp: two standard errors of the bound = half the bound
for B0,dl,R1,bd in ((6,.25,1.1e-8,2.5e-7),(1,.08,7.1e-9,7.5e-8)): e=bd/(4*2**.5*(B0-dl)/dl); print('ramp from %g T: moment of the cell %.1e A m2, allowed error of one point %.1e A m2 = %.2f per cent'%(B0,4.06e-7*B0,e,100*e/(4.06e-7*B0)))
print('ramp from 6 T stopped at 2 T: a magnet must lose %.1e A m2 between 5.75 and 2 T'%(1.1e-8*3.75/.25-.3e-8))
# ramp test at 30 K
F=np.array([[0,0]]+d['trapped_after_FC_at_30K_share_of_saturation'],float); ms=d['saturation_30K_A_m2']; V=np.pi*(42.5e-6)**2*2.8e-6
for B0,dl in ((6,.25),(6,.8),(1,.08)):
    R1=ms*f(F,1e3*dl); R2=ms*f(F,1e3*B0)-R1; need=.5*(R1*(B0-dl)/dl-R2); print('ramp from %g T: rise in the first %.2f T %.1e A m2, in the rest %.1e ; change of the cell background in the first step %.0e ; a magnet with any linear background needs a saturation moment %.1e A m2 = %.1f times the trapped moment = %.1e A/m in the sample volume'%(B0,dl,R1,R2,4.06e-7*dl,need,need/ms,need/V))
