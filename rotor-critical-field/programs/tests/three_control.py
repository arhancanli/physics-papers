# control: without the entropy term the inequality at T>0 must fail at high T (one mode, small t)
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"three_thermal.py")).read().split('for name,bonds in')[0]; exec(src)
for name,bonds,U,T,c in (("ring4",ring,6.,3.,5),("torus2x2",tor,6.,3.,5),("torus2x2",tor,12.,8.,5),("torus2x2",tor,1.,.5,5)):
    A=rng.uniform(-1,1,len(bonds))*.02; F0,_=gibbs(bonds,0*A,U,T,c); FA,C=gibbs(bonds,A,U,T,c); D=lap(bonds,A); l,v=np.linalg.eigh(D); r=U/2; best=[0,0]
    for t in (.01,.03,.1,.3):
        for ent_ in (0,1):
            tj=np.full(4,1e-7); tj[-1]=t; n=(T+np.sqrt(T*T+r*l))/l if ent_ else np.sqrt(r/l)
            a=generic((v*tj)@v.conj().T,(v*(tj*n))@v.conj().T,D,C,U,T,FA-F0); best[0]=max(best[0],a[2]); best[1]=max(best[1],a[0])
    print(name,U,T,"without entropy %.3f (must exceed 1), with entropy %.3f"%tuple(best))
    top=max(globals().get("top",0),best[0]); topw=max(globals().get("topw",0),best[1])
print("RESULT control: largest without entropy %.3f, with entropy %.3f"%(top,topw))
