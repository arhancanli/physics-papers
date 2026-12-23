# zero_temperature_2.py: the numbers at T=0 of Sections 2 and 12, written separately from zero_temperature_1.py.
# Order constant max_b min_e [1/2-b d(1-h(e))-int (1-bE)^+ (d(c1+c2 C)/(2E))^(1/2)], C=1-E/(2d). The integrand decreases in E, and E increases in q_i on [0,pi]:
# the value at the lower corner of a mesh cell gives an upper bound. Uniform mesh; double precision with a relative allowance of 1e-9.
import numpy as np
mesh={}
for d,n in ((2,12000),(3,560)):
    h=np.pi/n; s=4*np.sin(np.arange(n)*h/2)**2*(1-1e-13); edges=np.concatenate([[0],np.geomspace(1e-9,4*d,60001)]); W=np.zeros(len(edges))
    # all cells are sorted into fine bins of E and counted at the LOWER end of the bin: still an upper bound
    E2=s if d==2 else (s[:,None]+s[None,:]).ravel()
    for i in range(n):
        E=s[i]+E2; E=E[1:] if i==0 else E; W+=np.bincount(np.maximum(np.searchsorted(edges,E,side='right')-1,0),minlength=len(edges))
    assert W[0]==0; mesh[d]=(edges[1:],W[1:]*(h/np.pi)**d,(2*h*np.log(1+np.sqrt(2)) if d==2 else 4*np.pi/8*1.5*h*h*1.0000001)*np.pi/2/np.pi**d)
def m(d,c,hopf,lo,hi,bs,cells=40):
    E,w,corner=mesh[d]; g=np.linspace(lo,hi,cells+1); best=-9
    for b in bs:
        v=9
        for x,y in zip(g[:-1],g[1:]):
            c1=max(c(x)[0],c(y)[0]); c2=max(c(x)[1],c(y)[1]); J=((np.maximum(1-b*E,0)*np.sqrt(np.maximum(d*(c1+c2*(1-E/(2*d)))/(2*E),0))*w).sum()+np.sqrt(d*(c1+c2)/2)*corner)*(1+1e-9)
            assert c2<=c1+1e-12 or 2*b*d*(c1+c2)>=c2; v=min(v,.5-b*d*(1-min(hopf(x),hopf(y)))-J)
        best=max(best,v)
    return best-1e-9
star={2:np.sqrt(6)/4+1e-12,3:np.sqrt(12)/6+1e-12}
print("m_3 >= %.5f"%m(3,lambda e:(e,min(e,2*(2/3-e))),lambda e:e,.5,star[3],(.11,.12,.13)))
for d,lams,bs in ((3,(.1,.4,.8,1.2),(.12,.14,.17,.2)),(2,(.02,.1),(.18,.2,.23))):
    for L in lams: print('staggered d=%d lam=%g : m >= %.5f'%(d,L,m(d,lambda e:(e+L/(2*d),e+L/d),lambda e:e-L/(2*d),.5,star[d],bs)),flush=True)
for d,dels,bs in ((3,(.1,.5,.8,1.,1.5,1.9),(.12,.15)),(2,(.1,.3),(.18,.21))):
    for a in dels: print('easy plane S=1/2 d=%d del=%g : m >= %.5f'%(d,a,m(d,lambda e:(e*(4+2*a)/(4+a),e*(4+2*a+a*a/2)/(4+a)),lambda e:4*e/(4+a),.5,(d+1)/(2*d),bs)),flush=True)
for d in (2,3):
    for a in (0,.5,1,1.5,2):
        E,w,corner=mesh[d]; c1=1+a/2; c2=c1+a*a/8; J=((np.maximum(1-E/(2*d),0)*np.sqrt(np.maximum(d*(c1+c2*(1-E/(2*d)))/(2*E),0))*w).sum()+np.sqrt(d*(c1+c2)/2)*corner)*(1+1e-9); h=8/(4+a); assert np.sqrt(h)>J; print('easy plane S=1 d=%d del=%g : m >= %.4f'%(d,a,h/2-np.sqrt(h)*J-1e-9),flush=True)
x=3.9; C=lambda y:y*np.exp(1-y); print('winding: %.5f  %.5f'%((np.pi**2/3-4*C(x)-4*sum(C(k*k*x)/k**2 for k in range(3,40,2))-1e-9)/x,(1+np.trapezoid([s*s*np.exp(1-s*s) for s in np.linspace(1,9,400001)],np.linspace(1,9,400001)))/np.pi))
print('RESULT zero_temperature_2 done')
