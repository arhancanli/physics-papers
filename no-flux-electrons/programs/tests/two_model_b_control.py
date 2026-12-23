# Second set: control for (3.1): flat field (pure gauge, E(A) = E(0)), adversarial h; right phase in D_b must hold, wrong phase and a price below the needed one must fail.
import os; src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"two_model_b.py")).read().split('if __name__')[0]; exec(src)
L=Lat((4,)).sector(None); rng=np.random.default_rng(2)
for t,J,U,V in [(.1,1,20,0),(1,.5,2,.3)]:
    z=np.zeros(4); E0=low(L.H(t,J,U,V,z))[0]; out={}
    for nm,wrong,price in (("right",False,1),("wrong phase",True,1),("price x 0.5",False,.5),("price x 0.3",False,.3)):
        best=9
        for tr in range(12):
            chi=rng.uniform(-np.pi,np.pi,4); a=np.array([chi[x]-chi[y] for x,y in L.b])/2; h=(rng.normal(size=4)+1j*rng.normal(size=4))
            ph=np.exp((-2j if wrong else 2j)*a)
            for it in range(12):
                w,v=low(L.H(t,J,U,V,a,h,wrong)); best=min(best,w-E0-(1-price)*J*np.sum(abs(h)**2)); b=[ex(L.bx[x],v) for x in range(4)]
                h=np.array([b[x]-ph[i]*b[y] for i,(x,y) in enumerate(L.b)])/price
        out[nm]=best
    print(f"flat field, t,J,U,V={t,J,U,V}: min(lhs-E0)", {k:round(float(v),5) for k,v in out.items()})
print("RESULT done MB",mem())
